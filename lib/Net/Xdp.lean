import Sys
import Net.Ip

/-!
# AF_XDP: the network card's queues, without the kernel's network stack

A small eBPF program runs in the card's driver on every frame that arrives. Frames that are UDP to this
node's port go into an AF_XDP socket, one per receive queue of the card; everything else (SSH, other
services, fragments, IPv6) goes on to the kernel as if nothing were there. The sockets share one region
of memory (the "UMEM") in 2,048-byte frames: each queue has its own frames, which the kernel fills and
this side hands back, and sending has its own, which this side fills with whole Ethernet frames and the
kernel hands back once sent.

The kernel socket for the port stays bound beside it: what the program passes on (and what comes over
loopback) is received there, and datagrams that do not leave by this card through its gateway (loopback,
the local network, other interfaces) are sent there. Next hops come from the kernel's own tables
(`/proc/net/route`, `/proc/net/arp`), so this side keeps no ARP of its own.

Setting it up needs `CAP_NET_RAW`, `CAP_NET_ADMIN`, `CAP_BPF` (and `CAP_IPC_LOCK`, or a locked-memory
limit above the region's size); using it afterwards needs none. The program is attached by a BPF link
held open by this process and its children: when they end, it is gone.
-/

namespace Xdp

def frame : UInt64 := 2048
/-- frames, fill-ring and receive-ring entries per queue -/
def rxSize : UInt64 := 256
/-- frames for sending, and the entries of the send and completion rings -/
def txSize : UInt64 := 1024

/-- A route from `/proc/net/route`, addresses with their first octet highest (as `Sys` takes them). -/
structure Route where
  dest : UInt32
  mask : UInt32
  gateway : UInt32
  iface : ByteArray
  deriving Inhabited

/-- One receive queue's socket and the rings this side reads. -/
structure Queue where
  fd : UInt64
  rxProd : UInt64
  rxCons : UInt64
  rxDesc : UInt64
  fillProd : UInt64
  fillDesc : UInt64
  deriving Inhabited

/-- `state` is this side's memory: `+0` the queue to look at first, `+8` frames queued to send and not yet
announced, `+16` the number of free send frames, `+24` this card's MAC, `+32` the gateway's, `+40` whether
that is known, `+48` sends since it was last looked up; the free send frames from `+64`, then the `pollfd`s. -/
structure Port where
  iface : ByteArray
  umem : UInt64
  queues : Array Queue
  txProd : UInt64
  txDesc : UInt64
  compProd : UInt64
  compCons : UInt64
  compDesc : UInt64
  state : UInt64
  ip : UInt32
  port : UInt16
  gateway : UInt32
  routes : Array Route
  link : UInt64
  /-- how it runs, said in the log -/
  mode : String
  deriving Inhabited

namespace Port

/-- Not in use. -/
def off : Port := ⟨ByteArray.empty, 0, Array.emptyWithCapacity 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Array.emptyWithCapacity 0, 0, ""⟩

end Port

-- ---------------------------------------------------------------- the kernel's tables, as text

/-- The whitespace-separated words of each line. -/
def table (b : ByteArray) : Array (Array ByteArray) := Id.run do
  let mut rows : Array (Array ByteArray) := Array.emptyWithCapacity 64
  let mut row : Array ByteArray := Array.emptyWithCapacity 12
  let mut word := ByteArray.emptyWithCapacity 32
  for h : i in [0:b.size] do
    have := h.upper
    let c := b[i]
    if c > 32 then
      word := word.push c
    else
      if word.size != 0 then
        row := row.push word
        word := ByteArray.emptyWithCapacity 32
      if c == 10 then
        rows := rows.push row
        row := Array.emptyWithCapacity 12
  return rows

def hexOf (w : ByteArray) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for h : i in [0:w.size] do
    have := h.upper
    let c := w[i]
    let d := if c >= 48 && c <= 57 then c - 48 else if c >= 65 && c <= 70 then c - 55 else if c >= 97 && c <= 102 then c - 87 else 0
    v := (v <<< 4) ||| d.toUInt64
  return v

/-- `/proc/net/route` writes an address as the hex of its four bytes read as a little-endian word. -/
def addrOf (w : ByteArray) : UInt32 :=
  let v := hexOf w
  ((v &&& 0xFF) <<< 24 ||| ((v >>> 8) &&& 0xFF) <<< 16 ||| ((v >>> 16) &&& 0xFF) <<< 8 ||| (v >>> 24) &&& 0xFF).toUInt32

def readRoutes : IO (Array Route) := do
  let mut out : Array Route := Array.emptyWithCapacity 16
  for row in table (← Sys.readFile "/proc/net/route" 1048576) do
    if h : 8 ≤ row.size then
      if row[0] != "Iface".toUTF8 then
        out := out.push ⟨addrOf row[1], addrOf row[7], addrOf row[2], row[0]⟩
  return out

/-- The MAC address the kernel has for `ip` on `iface` (empty if it has none, or none complete). -/
def arp (ip : UInt32) (iface : ByteArray) : IO ByteArray := do
  for row in table (← Sys.readFile "/proc/net/arp" 1048576) do
    if h : 6 ≤ row.size then
      let w := row[0]
      if Ip.parseAt w 0 w.size == ip && row[5] == iface && hexOf row[2] &&& 2 != 0 then
        let mut mac := ByteArray.emptyWithCapacity 6
        let text := row[3]
        for k in [0:6] do
          mac := mac.push (hexOf (text.extract (3 * k) (3 * k + 2))).toUInt8
        return mac
  return ByteArray.empty

-- ---------------------------------------------------------------- the program

/-- One eBPF instruction: opcode, destination and source registers, offset, immediate. -/
def insn (code dst src off imm : UInt64) : ByteArray :=
  ByteArray.empty |>.push code.toUInt8 |>.push ((src <<< 4) ||| dst).toUInt8 |>.push off.toUInt8 |>.push (off >>> 8).toUInt8
    |>.push imm.toUInt8 |>.push (imm >>> 8).toUInt8 |>.push (imm >>> 16).toUInt8 |>.push (imm >>> 24).toUInt8

/-- For each frame: if it is an unfragmented IPv4 datagram without options, UDP, to one of `ports`, into
the socket of the queue it came in on (map `map`), or, if that queue has none, on to the kernel; anything
else on to the kernel (`XDP_PASS`). -/
def program (map : UInt64) (ports : Array UInt16) : ByteArray := Id.run do
  let n := ports.size.toUInt64
  let redirect := 16 + n
  let pass := redirect + 6
  let mut p := ByteArray.emptyWithCapacity 256
  p := p ++ insn 0x61 2 1 0 0                    -- r2 = ctx.data
  p := p ++ insn 0x61 3 1 4 0                    -- r3 = ctx.data_end
  p := p ++ insn 0xbf 4 2 0 0                    -- r4 = r2 + 42: Ethernet, IPv4 and UDP headers
  p := p ++ insn 0x07 4 0 0 42
  p := p ++ insn 0x2d 4 3 (pass - 5) 0           -- shorter: pass
  p := p ++ insn 0x69 5 2 12 0                   -- EtherType IPv4
  p := p ++ insn 0x55 5 0 (pass - 7) 0x0008
  p := p ++ insn 0x71 5 2 14 0                   -- version 4, 20-byte header
  p := p ++ insn 0x55 5 0 (pass - 9) 0x45
  p := p ++ insn 0x71 5 2 23 0                   -- UDP
  p := p ++ insn 0x55 5 0 (pass - 11) 17
  p := p ++ insn 0x69 5 2 20 0                   -- neither a fragment nor followed by one
  p := p ++ insn 0x57 5 0 0 0xff3f
  p := p ++ insn 0x55 5 0 (pass - 14) 0
  p := p ++ insn 0x69 5 2 36 0                   -- the destination port
  for h : k in [0:ports.size] do
    let port := (ports[k]'h.upper).toUInt64
    p := p ++ insn 0x15 5 0 (redirect - (16 + k.toUInt64)) (((port &&& 0xFF) <<< 8) ||| (port >>> 8))
  p := p ++ insn 0x05 0 0 (pass - (16 + n)) 0    -- none of them: pass
  p := p ++ insn 0x61 2 1 16 0                   -- r2 = ctx.rx_queue_index
  p := p ++ insn 0x18 1 1 0 map ++ insn 0 0 0 0 0  -- r1 = the map
  p := p ++ insn 0xb7 3 0 0 2                    -- r3 = XDP_PASS, should the queue have no socket
  p := p ++ insn 0x85 0 0 0 51                   -- bpf_redirect_map
  p := p ++ insn 0x95 0 0 0 0
  p := p ++ insn 0xb7 0 0 0 2                    -- pass: r0 = XDP_PASS
  p := p ++ insn 0x95 0 0 0 0
  return p

-- ---------------------------------------------------------------- system calls

/-- Zeroed memory for the kernel to read or write: its address. The array is kept alive by the caller. -/
def zeroed (n : Nat) : IO (ByteArray × UInt64) := do
  let b := Sys.scratch n
  let a := Unsafe.addr b + 24
  Mem.fill a 0 n.toUInt64
  return (b, a)

def bpf (cmd a : UInt64) : IO UInt64 := Sys.syscall 321 cmd a 128 0 0 0

def setOpt (fd opt value : UInt64) : IO Bool := do
  let (b, a) ← zeroed 8
  Mem.store32 a value
  let r ← Sys.syscall 54 fd 283 opt a 4 0
  return b.size == 0 && !Sys.isErr r

/-- An interface request (`struct ifreq`) for `iface`. -/
def ifreq (iface : ByteArray) : IO (ByteArray × UInt64) := do
  let (b, a) ← zeroed 40
  Mem.copy a (Unsafe.addr iface + 24) (min 15 iface.size).toUInt64
  return (b, a)

def mapRing (fd size offset : UInt64) : IO UInt64 := do
  let r ← Sys.syscall 9 0 size 3 0x8001 fd offset
  return if Sys.isErr r then 0 else r

/-- A socket for queue `q`: its rings mapped, its frames handed to the kernel, bound with `flags` (the
first registers the UMEM; the others share it through `shared`). With `send`, a send ring too. Returns
the queue (fd 0 if it could not be made) and the send ring's producer and descriptors and the completion
ring's producer, consumer and descriptors. -/
def queue (ifindex q umem size flags shared : UInt64) (send : Bool) : IO (Queue × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let none_ : Queue × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 := (⟨0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0)
  let fd ← Sys.syscall 41 44 3 0 0 0 0
  if Sys.isErr fd then
    return none_
  let (reg, r) ← zeroed 24
  Mem.store64 r umem
  Mem.store64 (r + 8) size
  Mem.store32 (r + 16) frame
  let registered := shared != 0 || !(Sys.isErr (← Sys.syscall 54 fd 283 4 r 24 0))
  let comp := if send then txSize else 64
  if !registered || reg.size != 0 || !(← setOpt fd 5 rxSize) || !(← setOpt fd 6 comp) || !(← setOpt fd 2 rxSize)
      || (send && !(← setOpt fd 3 txSize)) then
    Sys.close fd
    return none_
  -- where each ring's producer, consumer and descriptors lie in its mapping (struct xdp_mmap_offsets)
  let (offs, o) ← zeroed 128
  let (len, l) ← zeroed 8
  Mem.store32 l 128
  let got ← Sys.syscall 55 fd 283 1 o l 0
  let rxP ← Mem.load64 o
  let rxC ← Mem.load64 (o + 8)
  let rxD ← Mem.load64 (o + 16)
  let txP ← Mem.load64 (o + 32)
  let txD ← Mem.load64 (o + 48)
  let frP ← Mem.load64 (o + 64)
  let frD ← Mem.load64 (o + 80)
  let crP ← Mem.load64 (o + 96)
  let crC ← Mem.load64 (o + 104)
  let crD ← Mem.load64 (o + 112)
  if Sys.isErr got || offs.size + len.size != 0 then
    Sys.close fd
    return none_
  let rxLen := rxD + rxSize * 16
  let fillLen := frD + rxSize * 8
  let cqLen := crD + comp * 8
  let txLen := txD + txSize * 16
  let rx ← mapRing fd rxLen 0
  let fill ← mapRing fd fillLen 0x100000000
  let cq ← mapRing fd cqLen 0x180000000
  let tx ← if send then mapRing fd txLen 0x80000000 else pure 0
  -- this queue's frames, all to the kernel to fill
  if rx != 0 && fill != 0 then
    for k in [0:rxSize.toNat] do
      Mem.store64 (fill + frD + k.toUInt64 * 8) ((q * rxSize + k.toUInt64) * frame)
    Mem.store32 (fill + frP) rxSize
  let (sa, sp) ← zeroed 16
  Mem.store16 sp 44
  Mem.store16 (sp + 2) flags
  Mem.store32 (sp + 4) ifindex
  Mem.store32 (sp + 8) q
  Mem.store32 (sp + 12) shared
  let bound := rx != 0 && fill != 0 && cq != 0 && (tx != 0 || !send) && !(Sys.isErr (← Sys.syscall 49 fd sp 16 0 0 0))
  if !bound || sa.size != 0 then
    -- (a mapping keeps its socket alive: all go before the socket is closed)
    if rx != 0 then
      Sys.unmap rx rxLen
    if fill != 0 then
      Sys.unmap fill fillLen
    if cq != 0 then
      Sys.unmap cq cqLen
    if tx != 0 then
      Sys.unmap tx txLen
    Sys.close fd
    return none_
  return (⟨fd, rx + rxP, rx + rxC, rx + rxD, fill + frP, fill + frD⟩, tx + txP, tx + txD, cq + crP, cq + crC, cq + crD)

-- ---------------------------------------------------------------- setting up

/-- Serves UDP `port` through the card that carries the default route (or `iface`), or says why it
cannot. `sock` is the port's kernel socket, already bound; it stays the fallback. -/
def setUp (sock : UInt64) (port : UInt16) (iface : String) : IO (Port × String) := do
  let routes ← readRoutes
  let mut name := iface.toUTF8
  let mut gateway : UInt32 := 0
  for r in routes do
    if r.dest == 0 && r.mask == 0 && gateway == 0 && (name.size == 0 || r.iface == name) then
      name := r.iface
      gateway := r.gateway
  if name.size == 0 then
    return (Port.off, "no default route")
  let (q1, a1) ← ifreq name
  let (q2, a2) ← ifreq name
  let (q3, a3) ← ifreq name
  let (q4, a4) ← ifreq name
  let (ch, c) ← zeroed 36
  Mem.store32 c 0x3c
  Mem.store64 (a4 + 16) c
  let r1 ← Sys.syscall 16 sock 0x8933 a1 0 0 0
  let r2 ← Sys.syscall 16 sock 0x8927 a2 0 0 0
  let r3 ← Sys.syscall 16 sock 0x8915 a3 0 0 0
  let r4 ← Sys.syscall 16 sock 0x8946 a4 0 0 0
  let ifindex ← Mem.load32 (a1 + 16)
  let mut ours := ByteArray.emptyWithCapacity 6
  for k in [0:6] do
    ours := ours.push (← Mem.load8 (a2 + 18 + k.toUInt64)).toUInt8
  let ip := ((← Mem.load8 (a3 + 20)) <<< 24 ||| (← Mem.load8 (a3 + 21)) <<< 16 ||| (← Mem.load8 (a3 + 22)) <<< 8 |||
    (← Mem.load8 (a3 + 23))).toUInt32
  let rxQueues ← Mem.load32 (c + 20)
  let combined ← Mem.load32 (c + 32)
  let queues : UInt64 := if Sys.isErr r4 then 1 else min 64 (max 1 (rxQueues + combined))
  if Sys.isErr r1 || Sys.isErr r2 || Sys.isErr r3 || q1.size + q2.size + q3.size + q4.size + ch.size != 0 then
    return (Port.off, s!"{String.fromUTF8! name}: its index and addresses cannot be read")
  -- the gateway's MAC: if the kernel has none yet, a datagram to the gateway makes it ask
  let mut mac ← arp gateway name
  if mac.size != 6 && gateway != 0 then
    let _ ← Sys.sendTo sock gateway 9 ByteArray.empty
    IO.sleep 200
    mac ← arp gateway name
  -- the map from queue to socket, the program, and the link that attaches it (in the driver if it can)
  let (m, ma) ← zeroed 128
  Mem.store32 ma 17
  Mem.store32 (ma + 4) 4
  Mem.store32 (ma + 8) 4
  Mem.store32 (ma + 12) 64
  let map ← bpf 0 ma
  if Sys.isErr map || m.size != 0 then
    return (Port.off, s!"an XSKMAP cannot be made (error {Sys.errno map}: is CAP_BPF and CAP_NET_ADMIN held?)")
  let code := program map #[port]
  let license := "MIT".toUTF8.push 0
  let (pa, pp) ← zeroed 128
  Mem.store32 pp 6
  Mem.store32 (pp + 4) (code.size / 8).toUInt64
  Mem.store64 (pp + 8) (Unsafe.addr code + 24)
  Mem.store64 (pp + 16) (Unsafe.addr license + 24)
  Mem.store32 (pp + 68) 37
  let prog ← bpf 5 pp
  if Sys.isErr prog || pa.size != 0 || code.size + license.size == 0 then
    Sys.close map
    return (Port.off, s!"the XDP program is refused (error {Sys.errno prog})")
  let (la, lp) ← zeroed 128
  Mem.store32 lp prog
  Mem.store32 (lp + 4) ifindex
  Mem.store32 (lp + 8) 37
  Mem.store32 (lp + 12) 4
  let mut link ← bpf 28 lp
  let mut where_ := "in the driver"
  if Sys.isErr link then
    Mem.store32 (lp + 12) 2
    link ← bpf 28 lp
    where_ := "in the kernel (generic: the driver has no XDP)"
  Sys.close prog
  if Sys.isErr link || la.size != 0 then
    Sys.close map
    return (Port.off, s!"the program cannot be attached to {String.fromUTF8! name} (error {Sys.errno link})")
  -- the UMEM, and a socket for each queue, copying: the program runs on the queues the card spreads all
  -- traffic over and copies only this port's frames out. (Zero-copy gives a socket queues of its own,
  -- which only traffic steered to them reaches: a card shared with other traffic would starve them.)
  let size := (queues * rxSize + txSize) * frame
  let umem ← Sys.syscall 9 0 size 3 0x21 0xFFFFFFFFFFFFFFFF 0
  if Sys.isErr umem then
    Sys.close link
    Sys.close map
    return (Port.off, "no memory for the UMEM")
  let first ← queue ifindex 0 umem size 2 0 true
  if first.1.fd == 0 then
    Sys.close link
    Sys.close map
    return (Port.off, s!"no AF_XDP socket can be bound to {String.fromUTF8! name} (is CAP_NET_RAW held, and CAP_IPC_LOCK or enough locked memory?)")
  let (q0, txProd, txDesc, compProd, compCons, compDesc) := first
  let mut qs : Array Queue := #[q0]
  for q in [1:64] do
    if q.toUInt64 < queues && qs.size == q then
      let (x, _, _, _, _, _) ← queue ifindex q.toUInt64 umem size 1 q0.fd false
      if x.fd != 0 then
        qs := qs.push x
  -- each socket into the map at its queue
  let mut mapped := 0
  for h : q in [0:qs.size] do
    let (u, ua) ← zeroed 32
    let (kv, k) ← zeroed 8
    Mem.store32 k q.toUInt64
    Mem.store32 (k + 4) (qs[q]'h.upper).fd
    Mem.store32 ua map
    Mem.store64 (ua + 8) k
    Mem.store64 (ua + 16) (k + 4)
    let r ← Sys.syscall 321 2 ua 32 0 0 0
    if !(Sys.isErr r) && u.size + kv.size == 0 then
      mapped := mapped + 1
  if mapped != qs.size then
    Sys.close link
    Sys.close map
    return (Port.off, "the sockets cannot be put in the program's map")
  -- this side's state: the send frames all free, both MACs, the descriptors to wait on
  let state ← Sys.mapMemory (4096 + txSize * 8 + (qs.size.toUInt64 + 1) * 8)
  for k in [0:txSize.toNat] do
    Mem.store64 (state + 64 + k.toUInt64 * 8) ((queues * rxSize + k.toUInt64) * frame)
  Mem.store64 (state + 16) txSize
  Mem.copy (state + 24) (Unsafe.addr ours + 24) 6
  if mac.size == 6 then
    Mem.copy (state + 32) (Unsafe.addr mac + 24) 6
    Mem.store64 (state + 40) 1
  let polls := state + 64 + txSize * 8
  for h : q in [0:qs.size] do
    Mem.store32 (polls + q.toUInt64 * 8) (qs[q]'h.upper).fd
    Mem.store16 (polls + q.toUInt64 * 8 + 4) 1
  Mem.store32 (polls + qs.size.toUInt64 * 8) sock
  Mem.store16 (polls + qs.size.toUInt64 * 8 + 4) 1
  let mode := s!"AF_XDP on {String.fromUTF8! name}, {where_}, copying, {qs.size} of {queues} queues{if mac.size == 6 then "" else "; sending through the kernel until the gateway's address is known"}"
  return (⟨name, umem, qs, txProd, txDesc, compProd, compCons, compDesc, state, ip, port, gateway, routes, link, mode⟩, mode)

-- ---------------------------------------------------------------- receiving

namespace Port

/-- The UDP datagram in a received frame (empty if the frame is not one). -/
def datagramAt (f len : UInt64) : IO Sys.Datagram := do
  let udp := ((← Mem.load8 (f + 38)) <<< 8) ||| (← Mem.load8 (f + 39))
  if len < 42 || udp < 8 || (← Mem.load16 (f + 12)) != 0x0008 || (← Mem.load8 (f + 14)) != 0x45 then
    return ⟨ByteArray.empty, 0, 0⟩
  let n := min (udp - 8) (len - 42)
  let buf ← Sys.setSize (Sys.scratch n.toNat) n
  Mem.copy (Unsafe.addr buf + 24) (f + 42) n
  let ip := (← Mem.load8 (f + 26)) <<< 24 ||| (← Mem.load8 (f + 27)) <<< 16 ||| (← Mem.load8 (f + 28)) <<< 8 ||| (← Mem.load8 (f + 29))
  let port := (← Mem.load8 (f + 34)) <<< 8 ||| (← Mem.load8 (f + 35))
  return ⟨buf, ip.toUInt32, port.toUInt16⟩

/-- The next datagram for the port: from the card's queues in turn, else from the kernel socket `sock`;
when there is none, waits up to `timeoutMs` for one. -/
def recv (p : Port) (sock timeoutMs : UInt64) : IO Sys.Datagram := do
  let n := p.queues.size.toUInt64
  for round in [0:2] do
    let start ← Mem.load64 p.state
    for k in [0:n.toNat] do
      let i := (start + k.toUInt64) % n
      if h : i.toNat < p.queues.size then
        let q := p.queues[i.toNat]
        let cons ← Mem.load32 q.rxCons
        if cons != (← Mem.load32 q.rxProd) then
          let d := q.rxDesc + (cons &&& (rxSize - 1)) * 16
          let addr ← Mem.load64 d
          let got ← datagramAt (p.umem + addr) (← Mem.load32 (d + 8))
          -- the frame goes back to the kernel to be filled again
          let f ← Mem.load32 q.fillProd
          Mem.store64 (q.fillDesc + (f &&& (rxSize - 1)) * 8) (addr &&& (0 - frame))
          Mem.store32 q.fillProd ((f + 1) &&& 0xFFFFFFFF)
          Mem.store32 q.rxCons ((cons + 1) &&& 0xFFFFFFFF)
          Mem.store64 p.state (i + 1)
          if got.data.size != 0 then
            return got
    let d ← Sys.recvFromWith sock 2048 0x40
    if d.data.size != 0 then
      return d
    if round == 0 then
      let _ ← Sys.syscall 7 (p.state + 64 + txSize * 8) (n + 1) timeoutMs 0 0 0
  return ⟨ByteArray.empty, 0, 0⟩

-- ---------------------------------------------------------------- sending

/-- The ones' complement sum of `n` bytes at `a`, taken as little-endian words, folded to 16 bits. -/
def sum (a n start : UInt64) : IO UInt64 := do
  let mut s := start
  let mut i : UInt64 := 0
  while i + 4 <= n do
    s := s + (← Mem.load32 (a + i))
    i := i + 4
  if i + 2 <= n then
    s := s + (← Mem.load16 (a + i))
    i := i + 2
  if i < n then
    s := s + (← Mem.load8 (a + i))
  s := (s &&& (0xFFFFFFFF : UInt64)) + (s >>> 32)
  for _ in [0:3] do
    s := (s &&& (0xFFFF : UInt64)) + (s >>> 16)
  return s

def put16 (a v : UInt64) : IO Unit := do
  Mem.store8 a (v >>> 8)
  Mem.store8 (a + 1) v

def put32 (a v : UInt64) : IO Unit := do
  put16 a (v >>> 16)
  put16 (a + 2) v

/-- Whether a datagram to `ip` leaves by this card through its gateway (the only next hop whose address is
kept), by the longest matching route. -/
def throughGateway (p : Port) (ip : UInt32) : Bool := Id.run do
  if ip >>> 24 == 127 || ip == p.ip then
    return false
  let mut best : UInt32 := 0
  let mut found := false
  let mut ours := false
  for r in p.routes do
    if ip &&& r.mask == r.dest && (!found || r.mask > best) then
      found := true
      best := r.mask
      ours := r.iface == p.iface && r.gateway == p.gateway && r.gateway != 0
  return found && ours

/-- Takes the program off the card (`BPF_LINK_DETACH`, whichever processes still hold the link): every
frame goes to the kernel again. -/
def detach (p : Port) : IO Unit := do
  let b := Sys.scratch 16
  let a := Unsafe.addr b + 24
  Mem.fill a 0 16
  Mem.store32 a p.link
  let _ ← Sys.syscall 321 34 a 16 0 0 0
  if b.size != 0 then
    pure ()

/-- Tells the kernel there are frames to send. -/
def flush (p : Port) : IO Unit := do
  if h : 0 < p.queues.size then
    if (← Mem.load64 (p.state + 8)) != 0 then
      Mem.store64 (p.state + 8) 0
      let _ ← Sys.syscall 44 p.queues[0].fd 0 0 0x40 0 0
      pure ()

/-- Puts a datagram from the port on the wire. False if it is not for this card's gateway, too large, or
no send frame is free: the caller sends it through the kernel. -/
def send (p : Port) (ip : UInt32) (dport : UInt16) (data : ByteArray) : IO Bool := do
  if data.size > 1472 || p.queues.size == 0 || !p.throughGateway ip then
    return false
  -- the gateway's MAC, looked up again now and then (and while unknown)
  let sends ← Mem.load64 (p.state + 48)
  Mem.store64 (p.state + 48) (sends + 1)
  if sends % 65536 == 65535 || ((← Mem.load64 (p.state + 40)) == 0 && sends % 1024 == 0) then
    let mac ← arp p.gateway p.iface
    if mac.size == 6 then
      Mem.copy (p.state + 32) (Unsafe.addr mac + 24) 6
      Mem.store64 (p.state + 40) 1
  if (← Mem.load64 (p.state + 40)) == 0 then
    return false
  -- frames the kernel has sent come back
  let mut c ← Mem.load32 p.compCons
  let done ← Mem.load32 p.compProd
  let mut free ← Mem.load64 (p.state + 16)
  while c != done do
    Mem.store64 (p.state + 64 + free * 8) (← Mem.load64 (p.compDesc + (c &&& (txSize - 1)) * 8))
    free := free + 1
    c := (c + 1) &&& 0xFFFFFFFF
  Mem.store32 p.compCons c
  if free == 0 then
    Mem.store64 (p.state + 16) 0
    return false
  free := free - 1
  Mem.store64 (p.state + 16) free
  let addr ← Mem.load64 (p.state + 64 + free * 8)
  let f := p.umem + addr
  let n := data.size.toUInt64
  -- Ethernet: to the gateway, from this card, IPv4
  Mem.copy f (p.state + 32) 6
  Mem.copy (f + 6) (p.state + 24) 6
  Mem.store16 (f + 12) 0x0008
  -- IPv4: 20-byte header, don't fragment, 64 hops, UDP
  Mem.store16 (f + 14) 0x0045
  put16 (f + 16) (28 + n)
  Mem.store32 (f + 18) 0x00400000
  Mem.store16 (f + 22) 0x1140
  Mem.store16 (f + 24) 0
  put32 (f + 26) p.ip.toUInt64
  put32 (f + 30) ip.toUInt64
  Mem.store16 (f + 24) (0xFFFF - (← sum (f + 14) 20 0))
  -- UDP, its checksum over the addresses, protocol and length too
  put16 (f + 34) p.port.toUInt64
  put16 (f + 36) dport.toUInt64
  put16 (f + 38) (8 + n)
  Mem.store16 (f + 40) 0
  Mem.copy (f + 42) (Unsafe.addr data + 24) n
  let udpLen : UInt64 := 8 + n
  let addresses ← sum (f + 26) 8 0
  let swapped : UInt64 := ((udpLen &&& 0xFF) <<< 8) ||| (udpLen >>> 8)
  let pseudo : UInt64 := addresses + 0x1100 + swapped
  let total ← sum (f + 34) udpLen pseudo
  let check : UInt64 := 0xFFFF - total
  Mem.store16 (f + 40) (if check == 0 then 0xFFFF else check)
  let t ← Mem.load32 p.txProd
  let d := p.txDesc + (t &&& (txSize - 1)) * 16
  Mem.store64 d addr
  Mem.store32 (d + 8) (42 + n)
  Mem.store32 (d + 12) 0
  Mem.store32 p.txProd ((t + 1) &&& 0xFFFFFFFF)
  let queued := (← Mem.load64 (p.state + 8)) + 1
  Mem.store64 (p.state + 8) queued
  if queued >= 32 then
    p.flush
  return true

end Port

end Xdp
