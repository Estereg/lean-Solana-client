import Sys

/-!
# io_uring: datagrams without a system call each

Two rings shared with the kernel: this side writes what it wants done into the submission ring (receive
a datagram into this buffer, send that one), the kernel writes what came of it into the completion ring,
and one `io_uring_enter` passes any number of both. A UDP socket is served by `rx` receives always
waiting in the kernel, each with its own buffer, and up to `tx` sends at once, submitted in batches.

This side's memory (one private mapping): a header (`+0` the head and `+8` the tail of the queue of
received slots, `+16` where the search for a free send slot starts, the queue itself from `+1024`), then
the slots, 2,304 bytes each: the buffer (2,048), its `msghdr` (at 2,048), `iovec` (2,112), `sockaddr_in`
(2,128), and a word (2,144): for a receive, the length received; for a send, whether it is in flight.
Receives are slots `[0, rx)`, sends `[rx, rx + tx)`.
-/

namespace Uring

def slotSize : UInt64 := 2304

structure Ring where
  fd : UInt64
  sock : UInt64
  sqTail : UInt64
  sqHead : UInt64
  sqMask : UInt64
  sqArray : UInt64
  sqes : UInt64
  cqHead : UInt64
  cqTail : UInt64
  cqMask : UInt64
  cqes : UInt64
  mem : UInt64
  rx : UInt64
  tx : UInt64
  /-- how long `recv` waits for a datagram -/
  timeoutMs : UInt64
  deriving Inhabited

namespace Ring

/-- No ring: the socket is served by plain system calls. -/
def off : Ring := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def slot (r : Ring) (i : UInt64) : UInt64 := r.mem + 4096 + i * slotSize

/-- Queues one operation on slot `i` (`op`: 10 receive, 9 send `len` bytes), to be submitted by the next `enter`. -/
def queue (r : Ring) (op i len : UInt64) : IO Unit := do
  let s := r.slot i
  -- the message: where the address goes, one buffer, no control data
  Mem.fill (s + 2048) 0 64
  Mem.store64 (s + 2048) (s + 2128)
  Mem.store32 (s + 2056) 16
  Mem.store64 (s + 2064) (s + 2112)
  Mem.store64 (s + 2072) 1
  Mem.store64 (s + 2112) s
  Mem.store64 (s + 2120) len
  let tail ← Mem.load32 r.sqTail
  let at_ := tail &&& r.sqMask
  let e := r.sqes + at_ * 64
  Mem.fill e 0 64
  Mem.store8 e op
  Mem.store32 (e + 4) r.sock
  Mem.store64 (e + 16) (s + 2048)
  Mem.store32 (e + 24) 1
  Mem.store64 (e + 32) i
  Mem.store32 (r.sqArray + at_ * 4) at_
  Mem.store32 r.sqTail (tail + 1)

/-- Submits what is queued, and with `wait` waits up to the ring's timeout for at least one completion. -/
def enter (r : Ring) (wait : Bool) : IO Unit := do
  let pending := ((← Mem.load32 r.sqTail) - (← Mem.load32 r.sqHead)) &&& 0xFFFFFFFF
  if !wait && pending == 0 then
    return
  -- the timeout, as `io_uring_getevents_arg` and the `__kernel_timespec` it points to
  let arg := Sys.scratch 48
  let a := Unsafe.addr arg + 24
  Mem.fill a 0 48
  Mem.store64 (a + 16) (a + 24)
  Mem.store64 (a + 24) (r.timeoutMs / 1000)
  Mem.store64 (a + 32) ((r.timeoutMs % 1000) * 1000000)
  let _ ← if wait then Sys.syscall 426 r.fd pending 1 9 a 24 else Sys.syscall 426 r.fd pending 0 0 0 0
  pure ()

/-- Takes what the kernel has finished: received slots join the queue of those ready, sends free theirs. -/
def reap (r : Ring) : IO Unit := do
  let mut head ← Mem.load32 r.cqHead
  let tail ← Mem.load32 r.cqTail
  while head != tail do
    let c := r.cqes + (head &&& r.cqMask) * 16
    let i ← Mem.load64 c
    let res ← Mem.load32 (c + 8)
    if i < r.rx then
      if res < 0x80000000 then
        Mem.store64 (r.slot i + 2144) res
        let t ← Mem.load64 (r.mem + 8)
        Mem.store32 (r.mem + 1024 + (t % r.rx) * 4) i
        Mem.store64 (r.mem + 8) (t + 1)
      else
        -- (a receive that failed is simply posted again)
        r.queue 10 i 2048
    else if i < r.rx + r.tx then
      Mem.store64 (r.slot i + 2144) 0
    head := (head + 1) &&& 0xFFFFFFFF
  Mem.store32 r.cqHead head

/-- A ring serving the bound socket `sock`, with `rx` receives waiting and room for `tx` sends, or none
(fd 0) where the kernel offers no io_uring, forbids it, or is too old to wait with a timeout. -/
def create (sock : UInt64) (rx tx timeoutMs : UInt64) : IO Ring := do
  let entries := rx + tx
  let params := Sys.scratch 120
  let p := Unsafe.addr params + 24
  Mem.fill p 0 120
  let fd ← Sys.syscall 425 entries p 0 0 0 0
  if Sys.isErr fd then
    return off
  -- one mapping for both rings (IORING_FEAT_SINGLE_MMAP), and timeouts on waits (IORING_FEAT_EXT_ARG)
  let features ← Mem.load32 (p + 20)
  if features &&& 0x101 != 0x101 then
    Sys.close fd
    return off
  let sqEntries ← Mem.load32 p
  let cqEntries ← Mem.load32 (p + 4)
  let sqSize := (← Mem.load32 (p + 64)) + sqEntries * 4
  let cqSize := (← Mem.load32 (p + 100)) + cqEntries * 16
  let rings ← Sys.syscall 9 0 (max sqSize cqSize) 3 0x8001 fd 0
  let sqes ← Sys.syscall 9 0 (sqEntries * 64) 3 0x8001 fd 0x10000000
  let mem ← Sys.mapMemory (4096 + entries * slotSize)
  if Sys.isErr rings || Sys.isErr sqes || mem == 0 then
    Sys.close fd
    return off
  let r : Ring := ⟨fd, sock, rings + (← Mem.load32 (p + 44)), rings + (← Mem.load32 (p + 40)),
    ← Mem.load32 (rings + (← Mem.load32 (p + 48))), rings + (← Mem.load32 (p + 64)), sqes,
    rings + (← Mem.load32 (p + 80)), rings + (← Mem.load32 (p + 84)), ← Mem.load32 (rings + (← Mem.load32 (p + 88))),
    rings + (← Mem.load32 (p + 100)), mem, rx, tx, timeoutMs⟩
  for i in [0:rx.toNat] do
    r.queue 10 i.toUInt64 2048
  r.enter false
  return r

/-- The next datagram received, or an empty one if none came within the timeout. -/
def recv (r : Ring) : IO Sys.Datagram := do
  let head ← Mem.load64 r.mem
  if head == (← Mem.load64 (r.mem + 8)) then
    r.reap
    if head == (← Mem.load64 (r.mem + 8)) then
      r.enter true
      r.reap
  if head == (← Mem.load64 (r.mem + 8)) then
    return ⟨ByteArray.empty, 0, 0⟩
  let i ← Mem.load32 (r.mem + 1024 + (head % r.rx) * 4)
  Mem.store64 r.mem (head + 1)
  let s := r.slot i
  let n ← Mem.load64 (s + 2144)
  let buf ← Sys.setSize (Sys.scratch n.toNat) n
  Mem.copy (Unsafe.addr buf + 24) s n
  let port := ((← Mem.load8 (s + 2130)) <<< 8) ||| (← Mem.load8 (s + 2131))
  let ip := ((← Mem.load8 (s + 2132)) <<< 24) ||| ((← Mem.load8 (s + 2133)) <<< 16) |||
    ((← Mem.load8 (s + 2134)) <<< 8) ||| (← Mem.load8 (s + 2135))
  -- the slot waits for the next datagram again
  r.queue 10 i 2048
  if ((← Mem.load32 r.sqTail) - (← Mem.load32 r.sqHead)) &&& 0xFFFFFFFF >= r.rx / 2 then
    r.enter false
  return ⟨buf, ip.toUInt32, port.toUInt16⟩

/-- Queues a datagram (sent at the next `flush` or `recv`, or once enough have queued). False if no send
slot came free in time or it does not fit, for the caller to send it some other way. -/
def send (r : Ring) (ip : UInt32) (port : UInt16) (data : ByteArray) : IO Bool := do
  if data.size > 2048 then
    return false
  let start ← Mem.load64 (r.mem + 16)
  let mut found := r.rx + r.tx
  for round in [0:2] do
    if found == r.rx + r.tx then
      if round == 1 then
        r.enter false
        r.reap
      for k in [0:r.tx.toNat] do
        let i := r.rx + (start + k.toUInt64) % r.tx
        if found == r.rx + r.tx && (← Mem.load64 (r.slot i + 2144)) == 0 then
          found := i
  if found == r.rx + r.tx then
    return false
  Mem.store64 (r.mem + 16) (found - r.rx + 1)
  let s := r.slot found
  Mem.copy s (Unsafe.addr data + 24) data.size.toUInt64
  let sa := Sys.sockaddr ip port
  Mem.copy (s + 2128) (Unsafe.addr sa + 24) 16
  Mem.store64 (s + 2144) 1
  r.queue 9 found data.size.toUInt64
  if ((← Mem.load32 r.sqTail) - (← Mem.load32 r.sqHead)) &&& 0xFFFFFFFF >= r.tx / 2 then
    r.enter false
  return true

/-- Submits whatever is queued. -/
def flush (r : Ring) : IO Unit := r.enter false

end Ring

end Uring
