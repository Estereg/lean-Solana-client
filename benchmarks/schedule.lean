import Solana.LeaderSchedule
import Crypto.Sha256
import Encoding.Hex

def voter (i : Nat) : Snapshot.Voter := Id.run do
  let mut key := ByteArray.emptyWithCapacity 32
  key := key.push i.toUInt8
  key := key.push (i >>> 8).toUInt8
  for _ in [0:30] do
    key := key.push 0
  return ⟨key, key, (i + 1).toUInt64, ByteArray.empty, key, 0⟩

-- Twenty deterministic tables with 8,192 voters and 10,000 slots.
def main : IO Unit := do
  let mut voters : Array Snapshot.Voter := Array.emptyWithCapacity 8192
  for i in [0:8192] do
    voters := voters.push (voter i)
  let manifest := { Snapshot.Manifest.failed "" with slotsPerEpoch := 10000, epochStakes := #[⟨42, 33558528, voters⟩] }
  let mut total : UInt64 := 0
  let mut check := ByteArray.empty
  for _ in [0:20] do
    let table := LeaderSchedule.table manifest 0
    total := total + table.size.toUInt64
    check := Sha256.hash table
  IO.println s!"{total} {Hex.encode check}"
