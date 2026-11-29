import Crypto.Mont

/-!
# secp256k1: recovering a public key from a signature

The curve of Bitcoin and Ethereum, `y² = x³ + 7` over the integers modulo
`p = 2²⁵⁶ − 2³² − 977`. Programs on Solana use one operation on it, through
a system call: given a message hash and a signature, find the public key
that made it (which is how an Ethereum address is checked).

Numbers are eight 32-bit digits, least significant first, each in a 64-bit
word. Nothing needs to be secret: every input is public.
-/

namespace Secp256k1

abbrev Num := Mont.Num

/-- The field's modulus `p`. -/
def p : Num := #[0xFFFFFC2F, 0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]
/-- The number of points `n`. -/
def n : Num := #[0xD0364141, 0xBFD25E8C, 0xAF48A03B, 0xBAAEDCE6, 0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]

def zero : Num := Mont.zero
def isZero (a : Num) : Bool := Mont.isZero a
def same (a b : Num) : Bool := Mont.same a b
/-- `a ≥ b`. -/
def atLeast (a b : Num) : Bool := Mont.atLeast a b

-- Arithmetic modulo `p` (coordinates) and modulo `n` (scalars) is Montgomery's: see `Crypto.Mont`.
def fp : Mont.Field := Mont.Field.make p
def fq : Mont.Field := Mont.Field.make n

def fmul (a b : Num) : Num := Mont.mul fp a b
def fadd (a b : Num) : Num := Mont.addMod p a b
def fsub (a b : Num) : Num := Mont.subMod p a b

/-- A point in Jacobian coordinates: `(X/Z², Y/Z³)`, with `Z = 0` for the point at infinity. The
coordinates are in Montgomery form. -/
structure Point where
  x : Num
  y : Num
  z : Num
  deriving Inhabited

def infinity : Point := ⟨fp.one, fp.one, zero⟩

def generator : Point :=
  ⟨fp.enter #[0x16F81798, 0x59F2815B, 0x2DCE28D9, 0x029BFCDB, 0xCE870B07, 0x55A06295, 0xF9DCBBAC, 0x79BE667E],
   fp.enter #[0xFB10D4B8, 0x9C47D08F, 0xA6855419, 0xFD17B448, 0x0E1108A8, 0x5DA4FBFC, 0x26A3C465, 0x483ADA77], fp.one⟩

def double (a : Point) : Point :=
  if isZero a.z || isZero a.y then infinity
  else
    let xx := fmul a.x a.x
    let yy := fmul a.y a.y
    let yyyy := fmul yy yy
    let t := fadd a.x yy
    let d0 := fsub (fsub (fmul t t) xx) yyyy
    let d := fadd d0 d0
    let e := fadd (fadd xx xx) xx
    let f := fmul e e
    let x3 := fsub f (fadd d d)
    let c8 := fadd (fadd (fadd yyyy yyyy) (fadd yyyy yyyy)) (fadd (fadd yyyy yyyy) (fadd yyyy yyyy))
    let y3 := fsub (fmul e (fsub d x3)) c8
    let yz := fmul a.y a.z
    ⟨x3, y3, fadd yz yz⟩

def add (a b : Point) : Point :=
  if isZero a.z then b
  else if isZero b.z then a
  else
    let z1z1 := fmul a.z a.z
    let z2z2 := fmul b.z b.z
    let u1 := fmul a.x z2z2
    let u2 := fmul b.x z1z1
    let s1 := fmul a.y (fmul b.z z2z2)
    let s2 := fmul b.y (fmul a.z z1z1)
    if same u1 u2 then
      if same s1 s2 then double a else infinity
    else
      let h := fsub u2 u1
      let r := fsub s2 s1
      let hh := fmul h h
      let hhh := fmul h hh
      let v := fmul u1 hh
      let x3 := fsub (fsub (fmul r r) hhh) (fadd v v)
      let y3 := fsub (fmul r (fsub v x3)) (fmul s1 hhh)
      ⟨x3, y3, fmul h (fmul a.z b.z)⟩

theorem below4 (x : UInt64) : (x &&& 3).toNat < 4 :=
  Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)

/-- `j·a + k·b` in one pass over the bits of both numbers, four at a time: the sixteen sums
`u·a + v·b` for `u`, `v` from 0 to 3 are made first. -/
def combine (j : Num) (a : Point) (k : Num) (b : Point) : Point := Id.run do
  if h : j.size ≥ 8 ∧ k.size ≥ 8 then
    -- table[4·u + v] = u·a + v·b
    let a2 := double a
    let a3 := add a2 a
    let b2 := double b
    let b3 := add b2 b
    let table : Vector Point 16 := #v[infinity, b, b2, b3, a, add a b, add a b2, add a b3,
      a2, add a2 b, add a2 b2, add a2 b3, a3, add a3 b, add a3 b2, add a3 b3]
    let mut result := infinity
    for s in [0:128] do
      let i := 127 - s
      have : i / 16 < j.size := by omega
      have : i / 16 < k.size := by omega
      result := double (double result)
      let u := ((j[i / 16] >>> (2 * (i % 16)).toUInt64) &&& 3).toNat
      let v := ((k[i / 16] >>> (2 * (i % 16)).toUInt64) &&& 3).toNat
      have : u < 4 := below4 _
      have : v < 4 := below4 _
      have : 4 * u + v < 16 := by omega
      if u != 0 || v != 0 then
        result := add result table[4 * u + v]
    return result
  else
    return infinity

/-- Thirty-two big-endian bytes at `o` as a number. -/
def ofBytes (b : ByteArray) (o : Nat) : Num := Mont.ofBytes b o true

/-- The public key (64 bytes: x then y) whose signature `(r, s)` over the
32-byte `hash` this is, given which of the candidate points to take
(`recovery`, 0 to 3). Empty if there is none. -/
def recover (hash : ByteArray) (recovery : Nat) (signature : ByteArray) : ByteArray := Id.run do
  if hash.size != 32 || signature.size != 64 || recovery > 3 then
    return ByteArray.empty
  let r := Mont.ofBytes signature 0 true
  let s := Mont.ofBytes signature 32 true
  if isZero r || isZero s || atLeast r n || atLeast s n then
    return ByteArray.empty
  -- the point R: its x is r (or r + n), its y the square root with the parity asked for
  let mut x := r
  if recovery >= 2 then
    -- r + n must still be below p
    if h : r.size ≥ 8 ∧ n.size ≥ 8 then
      let mut sum : Num := Array.emptyWithCapacity 9
      let mut carry : UInt64 := 0
      for hi : i in [0:8] do
        have : i < r.size := by have : i < 8 := hi.upper; omega
        have : i < n.size := by have : i < 8 := hi.upper; omega
        let t := r[i] + n[i] + carry
        sum := sum.push (t &&& 0xFFFFFFFF)
        carry := t >>> 32
      if carry != 0 || atLeast sum p then
        return ByteArray.empty
      x := sum
    else
      return ByteArray.empty
  let xm := fp.enter x
  let rhs := fadd (fmul (fmul xm xm) xm) (fp.enter #[7, 0, 0, 0, 0, 0, 0, 0])
  -- p is 3 modulo 4: a square root, if there is one, is the (p + 1)/4-th power
  let exponent : Num := #[0xBFFFFF0C, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x3FFFFFFF]
  let mut y := Mont.pow fp rhs exponent
  if !(same (fmul y y) rhs) then
    return ByteArray.empty
  if Mont.bit (fp.leave y) 0 != (recovery % 2 == 1) then
    y := fsub zero y
  -- the key is (s·R − z·G) / r: the two products are made together
  let h := Mont.ofBytes hash 0 true
  let z := if atLeast h n then Mont.subRaw h n else h
  let rInverse := Mont.inv fq (fq.enter r)
  let u1 := Mont.subMod n zero (fq.leave (Mont.mul fq (fq.enter z) rInverse))
  let u2 := fq.leave (Mont.mul fq (fq.enter s) rInverse)
  let q := combine u1 generator u2 ⟨xm, y, fp.one⟩
  if isZero q.z then
    return ByteArray.empty
  -- back from Jacobian coordinates
  let zInverse := Mont.inv fp q.z
  let zz := fmul zInverse zInverse
  return Mont.toBytes (fp.leave (fmul q.x zz)) true ++ Mont.toBytes (fp.leave (fmul q.y (fmul zz zInverse))) true

end Secp256k1
