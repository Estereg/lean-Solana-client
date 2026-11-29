import Net.Uring
import Net.Xdp

/-!
# A UDP port, served the fastest way the machine allows

AF_XDP, where the port has been set up on the network card beforehand (`Xdp.setUp`, which needs
privileges; the node does it for its own port); else io_uring; else, where the kernel forbids both or
lacks them (a container's seccomp filter, `kernel.io_uring_disabled`, an old kernel), one system call a
datagram. The kernel socket is bound either way: it holds the port, and AF_XDP falls back on it.
-/

namespace Udp

structure Port where
  sock : UInt64
  ring : Uring.Ring
  xdp : Xdp.Port
  timeoutMs : UInt64
  deriving Inhabited

/-- Serves the bound socket `sock`, waiting at most `timeoutMs` in each `recv`: through `xdp` if it is set
up, else (with `ring`) through io_uring if the kernel allows it, keeping `rx` receives waiting (none for a
process that only sends on a socket another receives on). A ring is a process's own: call this after `fork`. -/
def over (sock timeoutMs rx : UInt64) (xdp : Xdp.Port) (ring : Bool) : IO Port := do
  let ring ← if xdp.queues.size != 0 || !ring then pure Uring.Ring.off else Uring.Ring.create sock rx 64 timeoutMs
  if ring.fd == 0 && xdp.queues.size == 0 then
    Sys.setTimeout sock 20 timeoutMs
  return ⟨sock, ring, xdp, timeoutMs⟩

/-- A new socket bound to `ip:port` (0 for any), served as `over` says; none (`sock` an error) if it
cannot be bound. -/
def bind (ip : UInt32) (port : UInt16) (timeoutMs : UInt64) : IO Port := do
  let sock ← Sys.udpSocket
  if Sys.isErr sock then
    return ⟨sock, Uring.Ring.off, Xdp.Port.off, timeoutMs⟩
  let r ← Sys.bind sock ip port
  if Sys.isErr r then
    Sys.close sock
    return ⟨r, Uring.Ring.off, Xdp.Port.off, timeoutMs⟩
  over sock timeoutMs 64 Xdp.Port.off true

namespace Port

def failed (p : Port) : Bool := Sys.isErr p.sock

/-- The next datagram, or an empty one if none came within the timeout. -/
def recv (p : Port) : IO Sys.Datagram :=
  if p.xdp.queues.size != 0 then p.xdp.recv p.sock p.timeoutMs
  else if p.ring.fd != 0 then p.ring.recv
  else Sys.recvFrom p.sock 2048

/-- Sends a datagram; through io_uring it goes at the next `recv` or `flush`, or once enough are queued. -/
def send (p : Port) (ip : UInt32) (port : UInt16) (data : ByteArray) : IO Unit := do
  if p.xdp.queues.size != 0 && (← p.xdp.send ip port data) then
    return
  if p.ring.fd != 0 && (← p.ring.send ip port data) then
    return
  let _ ← Sys.sendTo p.sock ip port data

/-- Hands the kernel whatever has been queued. -/
def flush (p : Port) : IO Unit := do
  if p.xdp.queues.size != 0 then
    p.xdp.flush
  if p.ring.fd != 0 then
    p.ring.flush

/-- How it is served, for the log. -/
def mode (p : Port) : String :=
  if p.xdp.queues.size != 0 then p.xdp.mode else if p.ring.fd != 0 then "io_uring" else "system calls"

end Port

end Udp
