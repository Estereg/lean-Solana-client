import Solana.ReplayState

/-! Epoch metadata is checked against the saved reward sysvar before replay uses it. -/
def main : IO Unit := do
  let mut row := ByteArray.emptyWithCapacity 56
  for _ in [0:56] do
    row := row.push 7
  let mut header := Wire.putU64 ByteArray.empty 3
  for v in #[(0 : UInt64), 1, 1] do
    header := Wire.putU64 header v
  let data := header ++ row
  let r := ReplayState.rewardsOfBytes data 2
  IO.println s!"valid rewards: {r.error == "" && r.starts.size == 3 && r.rows == row}"
  IO.println s!"partition count mismatch: {(ReplayState.rewardsOfBytes data 1).error != ""}"
  IO.println s!"short row: {(ReplayState.rewardsOfBytes (data.extract 0 (data.size - 1)) 2).error != ""}"
  IO.println s!"missing header: {(ReplayState.rewardsOfBytes ByteArray.empty 2).error != ""}"
  let notZero := Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 2) 1) 1 ++ row
  IO.println s!"first partition starts at zero: {(ReplayState.rewardsOfBytes notZero 1).error != ""}"
  let backward := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 3) 0) 1) 0 ++ row
  IO.println s!"partitions ordered: {(ReplayState.rewardsOfBytes backward 2).error != ""}"
  let missing := Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 2) 0) 0 ++ row
  IO.println s!"all rows covered: {(ReplayState.rewardsOfBytes missing 1).error != ""}"
  let beyond := Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 2) 0) 2 ++ row
  IO.println s!"partitions within rows: {(ReplayState.rewardsOfBytes beyond 1).error != ""}"
  let mut key := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    key := key.push i.toUInt8
  let mut bls := ByteArray.emptyWithCapacity 48
  for i in [0:48] do
    bls := bls.push (i + 5).toUInt8
  let stake : Snapshot.EpochStakes := ⟨42, 1000, #[⟨key, key, 1000, bls, key, 42⟩]⟩
  let decoded := ReplayState.stakesOfBytes (ReplayState.stakesBytes stake)
  IO.println s!"stakes round trip: {decoded.voters.size == 1 && ReplayState.stakesBytes decoded == ReplayState.stakesBytes stake}"
  let mut bank := Wire.putU64 ReplayState.bankMagic 10
  for _ in [0:2136] do
    bank := bank.push 0
  IO.println s!"V2 bank layout: {ReplayState.validBank bank}"
  let legacyBank := ReplayState.legacyBankMagic ++ bank.extract 8 bank.size
  IO.println s!"V1 bank layout: {ReplayState.validBank legacyBank}"
  IO.println s!"incomplete bank rejected: {!ReplayState.validBank (bank.extract 0 (bank.size - 1))}"
  IO.println s!"partial blockhash rejected: {!ReplayState.validBank (bank.push 0)}"
  let mut full := bank
  for _ in [0:32 * 151] do
    full := full.push 0
  IO.println s!"full recent hash queue: {ReplayState.validBank full}"
  for _ in [0:32] do
    full := full.push 0
  IO.println s!"oversized hash queue rejected: {!ReplayState.validBank full}"
