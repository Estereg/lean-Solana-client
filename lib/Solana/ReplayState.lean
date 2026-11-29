import Solana.Snapshot
import Sys

/-! The epoch metadata saved beside a replay checkpoint. Files are indexed by
   epoch so that restarting at an older checkpoint does not load a later turn. -/
namespace ReplayState

structure ReadResult where
  data : ByteArray
  ok : Bool
  missing : Bool

/-- Reads a bounded regular file completely; distinguish a missing file from a failed read. -/
def read (path : String) (limit : UInt64) : IO ReadResult := do
  let fd ← Sys.openFile path 0
  if Sys.isErr fd then
    return ⟨ByteArray.empty, false, Sys.errno fd == 2⟩
  let size ← Sys.fileSize fd
  if size > limit then
    Sys.close fd
    return ⟨ByteArray.empty, false, false⟩
  let data ← Sys.readAt fd 0 size.toNat
  Sys.close fd
  return ⟨data, data.size.toUInt64 == size, false⟩

/-- An epoch's stakes as the replay worked them out: a 16-byte header and 160 bytes per voter. -/
def stakesBytes (e : Snapshot.EpochStakes) : ByteArray := Id.run do
  let mut b := Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 16) e.epoch) e.total
  for v in e.voters do
    b := b ++ v.vote ++ v.node ++ Wire.putU64 (Wire.putU64 (ByteArray.emptyWithCapacity 16) v.stake) v.commission ++ v.bls ++ v.collector
  return b

def stakesOfBytes (b : ByteArray) : Snapshot.EpochStakes := Id.run do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity (b.size / 160)
  for k in [0:(b.size - 16) / 160] do
    let o := 16 + 160 * k
    voters := voters.push ⟨b.extract o (o + 32), b.extract (o + 32) (o + 64), Wire.u64 b (o + 64), b.extract (o + 80) (o + 128),
      b.extract (o + 128) (o + 160), Wire.u64 b (o + 72)⟩
  return ⟨Wire.u64 b 0, Wire.u64 b 8, voters⟩

def stakesPath (dir : String) (epoch : UInt64) : String := s!"{dir}/stakes-{epoch}.bin"
def rewardsPath (dir : String) (epoch : UInt64) : String := s!"{dir}/rewards-{epoch}.bin"

/-- Load exactly the additional epochs committed by the saved bank, not files from later turns. -/
def restoreStakes (dir : String) (initial : Array Snapshot.EpochStakes) (through : UInt64) : IO (Array Snapshot.EpochStakes × String) := do
  let mut known := initial
  let mut newest : UInt64 := 0
  for e in known do
    if e.epoch > newest then
      newest := e.epoch
  if known.size == 0 then
    return (known, "snapshot records no epoch stakes")
  while newest < through do
    let epoch := newest + 1
    let path := stakesPath dir epoch
    let r ← read path 0x1000000
    if !r.ok || r.data.size < 16 || (r.data.size - 16) % 160 != 0 || Wire.u64 r.data 0 != epoch then
      return (known, s!"cannot restore epoch stakes from {path}")
    known := known.push (stakesOfBytes r.data)
    newest := epoch
  return (known, "")

structure Rewards where
  starts : Array UInt64
  rows : ByteArray
  error : String

def badRewards : Rewards := ⟨Array.emptyWithCapacity 0, ByteArray.empty, "invalid stake reward metadata"⟩

/-- Check the partition count and the complete, ordered partition boundaries against the saved reward sysvar. -/
def rewardsOfBytes (b : ByteArray) (partitions : UInt64) : Rewards := Id.run do
  let shares := Wire.u64 b 0
  if b.size < 8 || shares == 0 || shares - 1 != partitions then
    return badRewards
  let end_ := Wire.skipN b 8 shares 8
  if !Wire.ok end_ || end_ > b.size || (b.size - end_) % 56 != 0 then
    return badRewards
  let rows := b.extract end_ b.size
  let mut starts : Array UInt64 := Array.emptyWithCapacity shares.toNat
  let mut last : UInt64 := 0
  for k in [0:shares.toNat] do
    let start := Wire.u64 b (8 + 8 * k)
    if (k == 0 && start != 0) || start < last || start > (rows.size / 56).toUInt64 then
      return badRewards
    starts := starts.push start
    last := start
  if last != (rows.size / 56).toUInt64 then
    return badRewards
  return ⟨starts, rows, ""⟩

/-- Legacy checkpoints used a single rewards.bin. It is safe to read it only if there is no
    record of a later turn that may have replaced it. New checkpoints use epoch-specific files. -/
def restoreRewards (dir : String) (epoch partitions : UInt64) : IO Rewards := do
  let r ← read (rewardsPath dir epoch) 0x10000000
  if r.ok then
    return rewardsOfBytes r.data partitions
  if !r.missing then
    return badRewards
  let later ← read (stakesPath dir (epoch + 2)) 0x1000000
  if !later.missing then
    return ⟨Array.emptyWithCapacity 0, ByteArray.empty, "legacy rewards.bin may belong to a later epoch"⟩
  let legacy ← read s!"{dir}/rewards.bin" 0x10000000
  if legacy.ok then
    return rewardsOfBytes legacy.data partitions
  return badRewards

-- ----------------------------------------------------------------- bank checkpoints

def bankMagic : ByteArray := "LSBANK02".toUTF8
def legacyBankMagic : ByteArray := "LSBANK01".toUTF8

/-- Fixed bank fields followed by at most 151 whole blockhashes. Both versions have the same bank layout. -/
def validBank (b : ByteArray) : Bool :=
  b.size >= 2152 && b.size <= 2152 + 32 * 151 && (b.size - 2152) % 32 == 0 &&
    (b.extract 0 8 == bankMagic || b.extract 0 8 == legacyBankMagic)

def keysPath (dir : String) (slot : UInt64) : String := s!"{dir}/stake-keys-{slot}.bin"

/-- V2 keys belong to the bank's exact slot. V1 uses the original filename. -/
def restoreKeys (dir : String) (bank : ByteArray) : IO ReadResult := do
  if !validBank bank then
    return ⟨ByteArray.empty, false, false⟩
  let path := if bank.extract 0 8 == bankMagic then keysPath dir (Wire.u64 bank 8) else s!"{dir}/stake-keys.bin"
  let r ← read path 0x10000000
  return { r with ok := r.ok && r.data.size % 32 == 0 }

/-- Publish the new keys first and the bank last. An earlier bank keeps its own keys until the new
    bank is durable. Re-publishing an identical V2 bank is a no-op, rather than rewriting its keys. -/
def writeCheckpoint (dir : String) (bank keys : ByteArray) : IO Bool := do
  if !validBank bank || bank.extract 0 8 != bankMagic || keys.size % 32 != 0 || keys.size > 0x10000000 then
    return false
  let slot := Wire.u64 bank 8
  let previous ← read s!"{dir}/bank.bin" 16384
  if previous.ok then
    if !validBank previous.data || Wire.u64 previous.data 8 > slot then
      return false
    if previous.data.extract 0 8 == bankMagic && Wire.u64 previous.data 8 == slot then
      let oldKeys ← restoreKeys dir previous.data
      return previous.data == bank && oldKeys.ok && oldKeys.data == keys
  else if !previous.missing then
    return false
  if !(← Sys.writeFileDurable (keysPath dir slot) dir keys) || !(← Sys.writeFileDurable s!"{dir}/bank.bin" dir bank) then
    return false
  if previous.ok && previous.data.extract 0 8 == bankMagic then
    Sys.unlink (keysPath dir (Wire.u64 previous.data 8))
  return true

end ReplayState
