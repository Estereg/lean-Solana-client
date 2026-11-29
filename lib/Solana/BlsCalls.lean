import Crypto.Bls12381
import Solana.Wire

/-!
# BLS12-381 for programs (SIMD-0388)

Programs reach the curve through `sol_curve_validate_point`,
`sol_curve_group_op` (add, subtract, multiply), `sol_curve_decompress` and
`sol_curve_pairing_map`. The curve id says what the bytes are: 5 a point of
the plain curve (G1), 6 a point of the twisted one (G2), 4 pairs of them for
the pairing; plus 0x80, numbers are big-endian (as Zcash writes them),
without it little-endian. Each call here is a function from its input bytes
to its output bytes, `none` where Agave answers 1; `Solana.Sbpf` charges for
it and moves the bytes. Points are read and written as blst does it, which
is what Agave runs.
-/

namespace BlsCalls
open Bls12381

/-- What a curve id names: 1 the plain curve, 2 the twisted one, 3 the pairing; 0 nothing. -/
def group (curve : UInt64) : Nat :=
  if curve == 5 || curve == 0x85 then 1
  else if curve == 6 || curve == 0x86 then 2
  else if curve == 4 || curve == 0x84 then 3
  else 0

/-- Little-endian bytes in big-endian order, and back: each 48-byte number reversed, and on the twisted
curve the two halves of each pair swapped. -/
def flip (b : ByteArray) (little twisted : Bool) : ByteArray := Id.run do
  if !little then
    return b
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let chunk := i.toUInt64 / 48
    let source := if twisted then chunk ^^^ 1 else chunk
    out := out.push (Wire.u8 b (48 * source + 47 - i.toUInt64 % 48).toNat).toUInt8
  return out

/-- The bytes in reverse order. -/
def reverse (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    out := out.push (Wire.u8 b (b.size - 1 - i)).toUInt8
  return out

/-- Is the first byte `flag` and every other zero? -/
def onlyFlag (b : ByteArray) (flag : UInt8) : Bool := Id.run do
  let mut first := true
  for x in b do
    if x != (if first then flag else 0) then
      return false
    first := false
  return true

/-- The 48 bytes at `o`, most significant first. -/
def raw (b : ByteArray) (o : Nat) : Fp :=
  if o > b.size then zero -- (what the bytes past the end read as)
  else #v[be64 b (o + 40), be64 b (o + 32), be64 b (o + 24), be64 b (o + 16), be64 b (o + 8), be64 b o]

/-- A coordinate: the number at `o`, or on the twisted curve a pair, its second half at `o` and its first at
`o2`; each must be below p. -/
def coordinateAt (b : ByteArray) (o o2 : Nat) (twisted : Bool) : Option Fp2 :=
  let first := raw b o
  let second := if twisted then raw b o2 else zero
  if atLeast first p || atLeast second p then none
  else some (if twisted then ⟨enter second, enter first⟩ else ⟨enter first, zero⟩)

/-- `x³ + 4` on the plain curve, `x³ + 4(1 + u)` on the twisted one. -/
def curveAt (x : Fp2) (twisted : Bool) : Fp2 := (x.sqr.mul x).add ⟨small 4, if twisted then small 4 else zero⟩

/-- A point written in full, big-endian: x then y. It must be on the curve, not necessarily in the group. The
flags may only say "the point at infinity", with every other byte zero; on the plain curve x may not be 0. -/
def wide (b : ByteArray) (twisted : Bool) : Option Point :=
  if b.size != (if twisted then 192 else 96) then none
  else if Wire.u8 b 0 &&& 0xE0 != 0 then (if onlyFlag b 0x40 then some Point.infinity else none)
  else
    match coordinateAt b 0 48 twisted, coordinateAt b (if twisted then 96 else 48) 144 twisted with
    | some x, some y =>
      if y.sqr.same (curveAt x twisted) && (twisted || !x.isZero) then some ⟨x, y, Fp2.one⟩ else none
    | _, _ => none

/-- A square root: on the plain curve it must be a number, not a pair. -/
def root (v : Fp2) (twisted : Bool) : Option Fp2 :=
  if twisted then v.sqrt
  else
    let r := fsqrt v.a
    if isRoot r v.a then some ⟨r, zero⟩ else none

/-- A point from its compressed form: x, big-endian, under three flags (compressed, the point at infinity,
the larger of the two y). -/
def narrow (b : ByteArray) (twisted : Bool) : Option Point :=
  let flags := Wire.u8 b 0
  if b.size != (if twisted then 96 else 48) || flags &&& 0x80 == 0 then none
  else if flags &&& 0x40 != 0 then (if onlyFlag b 0xC0 then some Point.infinity else none)
  else
    match coordinateAt (if h : b.size > 0 then b.set 0 (flags &&& 0x1F).toUInt8 else b) 0 48 twisted with
    | none => none
    | some x =>
      match root (curveAt x twisted) twisted with
      | none => none
      | some y => if !twisted && x.isZero then none else some ⟨x, if y.larger != (flags &&& 0x20 != 0) then y.neg else y, Fp2.one⟩

/-- Is the point in the group of order r? On the twisted curve `psi` says; on the plain one, r times it must be nothing. -/
def inGroup (a : Point) (twisted : Bool) : Bool :=
  if twisted then a.inGroup else (a.scale order).isInfinity

/-- A number's 48 bytes, least significant first. -/
def littleBytes (a : Fp) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 48
  for w in leave a do
    for j in [0:8] do
      out := out.push (w >>> (8 * j).toUInt64).toUInt8
  return out

/-- The point written in full, big-endian: the reverse of its numbers, last first, each least significant byte
first. The point at infinity is its flag and zeros. -/
def encode (a : Point) (twisted : Bool) : ByteArray :=
  if a.isInfinity then Fast.pushZeros ((ByteArray.emptyWithCapacity 192).push 0x40) (if twisted then 191 else 95)
  else
    let q := a.affine
    reverse (if twisted then littleBytes q.y.a ++ littleBytes q.y.b ++ littleBytes q.x.a ++ littleBytes q.x.b
      else littleBytes q.y.a ++ littleBytes q.x.a)

/-- A scalar: 32 bytes, most significant first unless `little`, below r. Four words, least significant first. -/
def scalar (b : ByteArray) (little : Bool) : Option (Array UInt64) := Id.run do
  if b.size != 32 then
    return none
  let mut words : Vector UInt64 4 := Vector.replicate 4 0
  for h : k in [0:4] do
    have : k < 4 := h.upper
    let mut w : UInt64 := 0
    for j in [0:8] do
      w := w ||| (Wire.u8 b (if little then 8 * k + j else 31 - 8 * k - j) <<< (8 * j).toUInt64)
    words := words.set k w
  let n := orderWords
  for k in [0:4] do
    let i := 3 - k
    have : i < 4 := by omega
    if words[i] != n[i] then
      return if words[i] < n[i] then some words.toArray else none
  return none

/-- `sol_curve_validate_point`: is it a point of the group? -/
def validate (curve : UInt64) (b : ByteArray) : Bool :=
  let twisted := group curve == 2
  match wide (flip b (curve < 0x80) twisted) twisted with
  | some a => inGroup a twisted
  | none => false

/-- `sol_curve_decompress`: a point of the group from its compressed form, written in full. -/
def decompress (curve : UInt64) (b : ByteArray) : Option ByteArray :=
  let twisted := group curve == 2
  let little := curve < 0x80
  match narrow (flip b little twisted) twisted with
  | some a => if inGroup a twisted then some (flip (encode a twisted) little twisted) else none
  | none => none

/-- `sol_curve_group_op`: the sum (`op` 0) or difference (1) of two points of the curve, in the group or not,
or (2) a scalar times a point of the group. -/
def groupOp (curve op : UInt64) (left right : ByteArray) : Option ByteArray :=
  let twisted := group curve == 2
  let little := curve < 0x80
  if op == 2 then
    match scalar left little, wide (flip right little twisted) twisted with
    | some k, some a => if inGroup a twisted then some (flip (encode (a.scale k) twisted) little twisted) else none
    | _, _ => none
  else
    match wide (flip left little twisted) twisted, wide (flip right little twisted) twisted with
    | some a, some b => some (flip (encode (a.add (if op == 1 then b.neg else b)) twisted) little twisted)
    | _, _ => none

/-- A number of the twelve-fold field laid out as blst has it: the coefficients of 1, w², w⁴, w, w³, w⁵, each
pair its first half first, each number least significant byte first. Big-endian is all of it reversed. -/
def gtBytes (f : Fp12) (little : Bool) : ByteArray := Id.run do
  let mut out := Fast.zeroed 576 576
  for h : e in [0:6] do
    have : e < 6 := h.upper
    let slot := if e % 2 == 0 then e / 2 else 3 + e / 2
    out := (littleBytes f[e].a ++ littleBytes f[e].b).copySlice 0 out (96 * slot) 96
  return if little then out else reverse out

/-- `sol_curve_pairing_map`: the product of the pairings of `n` points of the plain curve (96 bytes each, in
`g1`) with as many of the twisted one (192 each, in `g2`), all in the group; at most eight pairs. -/
def pairing (curve : UInt64) (n : Nat) (g1 g2 : ByteArray) : Option ByteArray := Id.run do
  let little := curve < 0x80
  if n > 8 then
    return none
  let mut plain : Array Point := Array.emptyWithCapacity n
  let mut twisted : Array Point := Array.emptyWithCapacity n
  for k in [0:n] do
    match wide (flip (g1.extract (96 * k) (96 * k + 96)) little false) false,
        wide (flip (g2.extract (192 * k) (192 * k + 192)) little true) true with
    | some a, some b =>
      if !(inGroup a false) || !(inGroup b true) then
        return none
      -- a pair with the point at infinity counts as one
      if !a.isInfinity && !b.isInfinity then
        plain := plain.push a
        twisted := twisted.push b
    | _, _ => return none
  -- (`miller` leaves out that the parameter is negative, which inverts the result)
  return some (gtBytes (conj12 (finalPower (miller plain twisted))) little)

/-- A call as a program makes it, `kind` 0 to 3: `sol_curve_validate_point` (curve, point),
`sol_curve_group_op` (curve, operation, left, right, result), `sol_curve_decompress` (curve, input,
result), `sol_curve_pairing_map` (curve, pairs, points of the plain curve, of the twisted one, result). -/
structure Call where
  /-- What it costs; 0 when Agave refuses the curve id or the operation, which ends the program. -/
  units : UInt64
  /-- Its two inputs: where, and how many bytes (none for 0). -/
  src1 : UInt64
  len1 : UInt64
  src2 : UInt64
  len2 : UInt64
  /-- Where the result goes. -/
  target : UInt64

/-- What the call with these arguments costs and reads. -/
def Call.of (kind : Nat) (curve r2 r3 r4 r5 : UInt64) : Call :=
  let g := group curve
  let point : UInt64 := if g == 2 then 192 else 96
  if kind == 0 && (g == 1 || g == 2) then ⟨if g == 1 then 1565 else 1968, r2, point, 0, 0, 0⟩
  else if kind == 1 && (g == 1 || g == 2) && r2 <= 2 then
    let units : UInt64 := if g == 1 then (if r2 == 0 then 128 else if r2 == 1 then 129 else 4627)
      else if r2 == 0 then 203 else if r2 == 1 then 204 else 8255
    ⟨units, r3, if r2 == 2 then 32 else point, r4, point, r5⟩
  else if kind == 2 && (g == 1 || g == 2) then ⟨if g == 1 then 2100 else 3050, r2, point / 2, 0, 0, r3⟩
  else if kind == 3 && g == 3 then
    -- (a thousand pairs already cost more than any budget)
    let n := if r2 > 1000 then 1000 else r2
    ⟨25445 + 13023 * (if n == 0 then 0 else n - 1), r3, 96 * n, r4, 192 * n, r5⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- What the call answers, 0 or (where Agave refuses its input) 1, and the bytes it writes. -/
def Call.run (kind : Nat) (curve r2 : UInt64) (x y : ByteArray) : UInt64 × ByteArray :=
  let out := if kind == 0 then (if validate curve x then some ByteArray.empty else none)
    else if kind == 1 then groupOp curve r2 x y
    else if kind == 2 then decompress curve x
    else pairing curve r2.toNat x y
  match out with
  | some bytes => (0, bytes)
  | none => (1, ByteArray.empty)

end BlsCalls
