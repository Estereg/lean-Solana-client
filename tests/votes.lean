import Solana.Votes
import Encoding.Hex

/-! The messages validators vote with: the six votes and what each signs, as bytes on the wire; and
certificates, the same votes added up with a bitmap of who signed, which hold when the named
validators' stake is enough and the sum is theirs.

The expected output was first produced by Agave's own crates (`agave-votor-messages`,
`agave-bls-cert-verify`, `solana-signer-store`, `solana-bls-signatures`) for the same seven
validators, votes and certificates, in a program kept outside this repository; this file must print
the same, byte for byte and verdict for verdict. -/

def hex (b : ByteArray) : String := Hex.encode b
def version : UInt64 := 50093
def slot : UInt64 := 475000123
def stakes : Array UInt64 := #[50, 40, 30, 20, 10, 5, 5]

def list (ranks : Array Nat) : String := Id.run do
  let mut s := ""
  for r in ranks do
    s := s ++ s!" {r}"
  return s

def main : IO Unit := do
  let block := Sha256.hash "a block".toUTF8
  let mut secrets : Array (Array UInt64) := Array.emptyWithCapacity 7
  let mut keys : Array Bls12381.Point := Array.emptyWithCapacity 7
  let mut all := Bls12381.Point.infinity
  for k in [0:7] do
    let secret := Alpenglow.blsKey (Sha256.hash s!"validator {k}".toUTF8)
    let key := Bls12381.generator.scale secret
    IO.println s!"validator {k}: stake {stakes[k]!}, key {hex (key.toBytes false)}"
    secrets := secrets.push secret
    keys := keys.push key
    all := all.add key
  let signers : Alpenglow.Signers := ⟨1099, keys, stakes, all, 160⟩

  -- the six votes, signed by validator 1
  for kind in [1:7] do
    let vote := Votes.cast secrets[1]! kind.toUInt8 slot block version
    let bytes := vote.bytes version
    IO.println s!"vote {kind} signs {hex (Votes.signed vote.kind vote version)}"
    IO.println s!"  and is sent as {bytes.size} bytes: {hex bytes}"
    match Votes.parse bytes version with
    | none => IO.println "  which does not read back"
    | some back =>
      if !(Votes.holds back keys[1]! version) || (kind == 1 && Votes.holds back keys[2]! version) || (Votes.parse bytes (version + 1)).isSome
          || (Votes.parse (bytes.push 0) version).isSome then
        IO.println "  which does not hold as it should"

  -- certificates: the kind, who signed the vote it is named after, who the weaker second vote
  let names := #["slot final, by 0 1 2", "slot final, by 3 4 5 6", "block final at once, by 0 1 2 3", "block final at once, by 0 1 2",
    "block notarized, by 0 1 3", "block notarized, by 0 1", "block notarized with second votes, 0 first and 1 2 second",
    "block notarized with second votes, all first votes", "slot skipped, 0 2 first and 1 second",
    "slot skipped, only second votes, by 0 1 4", "slot final, with a bitmap in threes"]
  let kinds : Array UInt8 := #[7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 7]
  let firsts : Array (Array Nat) := #[#[0, 1, 2], #[3, 4, 5, 6], #[0, 1, 2, 3], #[0, 1, 2], #[0, 1, 3], #[0, 1], #[0], #[0, 1, 2], #[0, 2], #[], #[0, 1]]
  let seconds : Array (Array Nat) := #[#[], #[], #[], #[], #[], #[], #[1, 2], #[], #[1], #[0, 1, 4], #[2]]
  for c in [0:names.size] do
    let kind := kinds[c]!
    let firstKind : UInt8 := if kind == 7 then 2 else if kind == 11 then 3 else 1
    let secondKind : UInt8 := if kind == 10 then 4 else if kind == 11 then 5 else firstKind
    let mut sum := Bls12381.Point.infinity
    let mut roles : Array Nat := Array.replicate 7 0
    for k in firsts[c]! do
      match Bls12381.Point.ofWide (Votes.cast secrets[k]! firstKind slot block version).signature with
      | some p => sum := sum.add p
      | none => IO.println "a signature is no point"
      roles := roles.set! k 1
    for k in seconds[c]! do
      match Bls12381.Point.ofWide (Votes.cast secrets[k]! secondKind slot block version).signature with
      | some p => sum := sum.add p
      | none => IO.println "a signature is no point"
      roles := roles.set! k 2
    let cert : Votes.Message := ⟨kind, slot, if Votes.namesBlock kind then block else ByteArray.empty, sum.toWide, Votes.bitmapOf roles⟩
    let bytes := cert.bytes version
    IO.println s!"certificate {kind}, {names[c]!}: bitmap {hex cert.bitmap}, {bytes.size} bytes: {hex bytes}"
    match Votes.parse bytes version with
    | none => IO.println "  which does not read back"
    | some back =>
      IO.println s!"  holds: {Votes.certified back signers version}"
      if c == 0 || c == 6 then
        IO.println s!"  holds (another shred version): {Votes.certified back signers (version + 1)}"
