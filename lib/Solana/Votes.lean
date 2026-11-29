import Solana.Alpenglow

/-!
# Votes and certificates, as validators send them to each other

Under Alpenglow a validator says what it thinks of a slot in votes: that a
block is the slot's (notarize), that the slot is final, that the slot is to
be skipped, and weaker second votes for a block or for skipping when its
first did not carry. Each is a BLS signature of a few bytes: the kind, the
slot, the block's id where one is meant, and the cluster's shred version.
Because such signatures add, anyone who has collected enough votes of a kind
can send on one certificate in their place: the signatures added up, and a
bitmap of who signed, by rank in the epoch's stake order.

This file is those messages: their bytes, signing a vote, and checking a
vote or a certificate against the epoch's validators (`Alpenglow.Signers`).
They travel as QUIC datagrams (`Net.Quic`), one message each.
-/

namespace Votes

/-- A vote (kinds 1 to 6: notarize, finalize, skip, notarize-fallback, skip-fallback, genesis) or a
certificate (7 to 12: finalize, fast-finalize, notarize, notarize-fallback, skip, genesis). `block` is
the 32-byte id for the kinds that name one and empty for the others; `signature` is a point of the
twisted curve written in full, 192 bytes; `bitmap` is a certificate's signers. -/
structure Message where
  kind : UInt8
  slot : UInt64
  block : ByteArray
  signature : ByteArray
  bitmap : ByteArray
  deriving Inhabited

def namesBlock (kind : UInt8) : Bool := kind == 1 || kind == 4 || kind == 6 || kind == 8 || kind == 9 || kind == 10 || kind == 12

/-- The message's bytes: version 1, the kind, the slot, the block if one is named, the signature, a
certificate's bitmap behind its length, and the shred version. -/
def Message.bytes (m : Message) (version : UInt64) : ByteArray :=
  let head := Wire.putU64 ((ByteArray.empty.push 1).push m.kind) m.slot ++ m.block ++ m.signature
  Fast.push16 (if m.kind > 6 then Wire.putU64 head m.bitmap.size.toUInt64 ++ m.bitmap else head) version

/-- A message from its bytes; none unless it is exactly one message of a known kind for this shred version. -/
def parse (b : ByteArray) (version : UInt64) : Option Message := Id.run do
  let kind := (Wire.u8 b 1).toUInt8
  if b.size < 204 || Wire.u8 b 0 != 1 || kind == 0 || kind > 12 then
    return none
  let signatureAt := if namesBlock kind then 42 else 10
  -- (a certificate's bitmap follows the signature, behind its length: 1,024 bytes at most)
  let length := (if kind > 6 then Wire.u64 b (signatureAt + 192) else 0).toNat
  if length > 1024 then
    return none
  let bitmapAt := signatureAt + (if kind > 6 then 200 else 192)
  if bitmapAt + length + 2 != b.size || Wire.u16 b (bitmapAt + length) != version then
    return none
  return some ⟨kind, Wire.u64 b 2, if namesBlock kind then b.extract 10 42 else ByteArray.empty, b.extract signatureAt (signatureAt + 192),
    b.extract bitmapAt (bitmapAt + length)⟩

/-- What the signers of a vote of this kind sign. -/
def signed (kind : UInt8) (m : Message) (version : UInt64) : ByteArray := Alpenglow.vote kind m.slot m.block version

/-- A vote of `kind` for a slot (and a block, for the kinds that name one), signed with a BLS secret. -/
def cast (secret : Array UInt64) (kind : UInt8) (slot : UInt64) (block : ByteArray) (version : UInt64) : Message :=
  let m : Message := ⟨kind, slot, if namesBlock kind then block else ByteArray.empty, ByteArray.empty, ByteArray.empty⟩
  { m with signature := ((Bls12381.hashToCurve (signed kind m version) Alpenglow.voteDomain).scale secret).toWide }

/-- Is this a vote, and is its signature that of the validator with this BLS key? -/
def holds (m : Message) (key : Bls12381.Point) (version : UInt64) : Bool :=
  match Bls12381.Point.ofWide m.signature with
  | none => false
  | some signature => m.kind <= 6 && Bls12381.verify key (signed m.kind m version) Alpenglow.voteDomain signature

/-- A vote's signature as a point, taken as written and not checked: votes are added up, and what they
add up to is checked once, as a certificate (checking each would take 20 ms a vote). -/
def point (m : Message) : Bls12381.Point :=
  let b := m.signature
  if Fast.byte b 0 &&& 0x40 != 0 then Bls12381.Point.infinity
  else ⟨⟨Bls12381.enter (Bls12381.coordinate b 48), Bls12381.enter (Bls12381.coordinate b 0)⟩,
    ⟨Bls12381.enter (Bls12381.coordinate b 144), Bls12381.enter (Bls12381.coordinate b 96)⟩, Bls12381.Fp2.one⟩

/-- What a bitmap says of a rank: 0 it did not sign, 1 it signed the vote the certificate is named
after, 2 it signed the weaker second vote (only a bitmap in threes can say so: five ranks a byte). -/
def role (bitmap : ByteArray) (rank : Nat) : Nat :=
  if bitmap.size < 3 || rank >= (Wire.u16 bitmap 1).toNat then 0
  else if Wire.u8 bitmap 0 == 0 then (if Alpenglow.named bitmap rank then 1 else 0)
  else ((Wire.u8 bitmap (3 + rank / 5)).toNat / (if rank % 5 == 0 then 1 else if rank % 5 == 1 then 3 else if rank % 5 == 2 then 9 else if rank % 5 == 3 then 27 else 81)) % 3

/-- A bitmap of `count` ranks, in twos if no rank has the second role and in threes otherwise. -/
def bitmapOf (roles : Array Nat) : ByteArray := Id.run do
  let count := roles.size
  let mut threes := false
  for r in roles do
    if r == 2 then
      threes := true
  let per := if threes then 5 else 8
  let mut b := Fast.push16 (ByteArray.empty.push (if threes then 1 else 0)) count.toUInt64
  let mut byte : UInt64 := 0
  for h : i in [0:count] do
    let place : UInt64 := if threes then (if i % 5 == 0 then 1 else if i % 5 == 1 then 3 else if i % 5 == 2 then 9 else if i % 5 == 3 then 27 else 81) else 1 <<< (i % 8).toUInt64
    byte := byte + (roles[i]'h.upper).toUInt64 * place
    if i % per == per - 1 || i + 1 == count then
      b := b.push byte.toUInt8
      byte := 0
  return b

/-- Is a certificate backed by the epoch's validators? Its bitmap must be well formed and name only
validators there are; the signature must be the named validators' signatures added up, of the vote the
certificate is named after or, for the two kinds that allow it (notarize-fallback and skip), of that
and the weaker second vote; and their stake must be three fifths of all, four for a fast finalization. -/
def certified (m : Message) (s : Alpenglow.Signers) (version : UInt64) : Bool := Id.run do
  let b := m.bitmap
  if m.kind < 7 || m.kind > 11 || b.size < 3 || Wire.u8 b 0 > 1 || s.total == 0 then
    return false
  let threes := Wire.u8 b 0 == 1
  let count := (Wire.u16 b 1).toNat
  let first : UInt8 := if m.kind == 7 then 2 else if m.kind == 11 then 3 else 1
  let second : UInt8 := if m.kind == 10 then 4 else if m.kind == 11 then 5 else 0
  if count > s.keys.size || b.size != 3 + (if threes then (count + 4) / 5 else (count + 7) / 8) || (threes && second == 0) then
    return false
  -- the keys of those who signed the first vote and of those who signed the second, added up
  let mut firsts := Bls12381.Point.infinity
  let mut seconds := Bls12381.Point.infinity
  let mut stake : UInt64 := 0
  for h : rank in [0:s.keys.size] do
    let r := role b rank
    if r != 0 then
      let key := s.keys[rank]'h.upper
      if key.isInfinity then
        return false
      if r == 1 then
        firsts := firsts.add key
      else
        seconds := seconds.add key
      stake := stake + (if h2 : rank < s.stakes.size then s.stakes[rank] else 0)
  for h : i in [3:b.size] do
    if threes && b[i]'h.upper >= 243 then
      return false
  match Bls12381.Point.ofWide m.signature with
  | none => return false
  | some signature =>
    let mut plain : Array Bls12381.Point := #[Bls12381.generator.neg]
    let mut twisted : Array Bls12381.Point := #[signature]
    if !firsts.isInfinity then
      plain := plain.push firsts
      twisted := twisted.push (Bls12381.hashToCurve (signed first m version) Alpenglow.voteDomain)
    if !seconds.isInfinity then
      plain := plain.push seconds
      twisted := twisted.push (Bls12381.hashToCurve (signed second m version) Alpenglow.voteDomain)
    return plain.size > 1 && 5 * stake >= (if m.kind == 8 then 4 else 3) * s.total && Bls12381.pairingsCancel plain twisted

end Votes
