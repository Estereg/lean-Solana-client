/-! Indexing that carries its proof: `a[i]`, `a[i]'h`, `set` with a proof, `Vector` for arrays of a known
length. The official toolchain checks every proof (Lean's kernel); leanc then emits no check, and
`--kernel KernelTest.` (in tests/run.sh) fails the build if one of these functions indexes without a proof. -/

namespace KernelTest


theorem mask_lt (x : UInt64) : (x &&& 511).toNat < 512 :=
  Nat.lt_of_le_of_lt (by rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)

def sum (a : Array UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for h : i in [0:a.size] do
    s := s + a[i]
  return s

def get4 (d : ByteArray) (o : Nat) : UInt64 :=
  if h : 4 ≤ d.size ∧ o ≤ d.size - 4 then d[o].toUInt64 + d[o + 3].toUInt64 else 0

def table (t : Array UInt8) (x : UInt64) (h : t.size = 512) : UInt8 :=
  t[(x &&& 511).toNat]'(by rw [h]; exact mask_lt x)

def bump (a : Array UInt64) (i : Nat) : Array UInt64 := Id.run do
  if h : i < a.size then
    have : i < a.size := h
    return a.set i (a[i] + 1)
  else
    return a

def poke (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  if h : i < b.size then b.set i v h else b

def bytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do
    b := b.push (i + 1).toUInt8
  return b

abbrev Fp := Vector UInt64 6

def zero : Fp := #v[0, 0, 0, 0, 0, 0]

def addLimbs (a b : Fp) : Fp := Id.run do
  let mut r := zero
  let mut carry : UInt64 := 0
  for h : i in [0:6] do
    let s := a[i] + carry
    let t := s + b[i]
    carry := (if s < carry then 1 else 0) + (if t < s then 1 else 0)
    r := r.set i t
  return r

def ofArray (x : Array UInt64) : Fp :=
  if h : x.size = 6 then ⟨x, h⟩ else zero

end KernelTest

open KernelTest in
def main : IO Unit := do
  IO.println s!"{sum #[1, 2, 3]} {get4 (bytes 5) 1} {get4 (bytes 1) 0}"
  IO.println s!"{table ((Array.replicate 512 (7 : UInt8)).set! 9 3) 521 (by simp)} {(bump #[5, 6] 1)[1]!} {(bump #[5] 4).size} {(poke (bytes 2) 1 9).size} {(poke (bytes 2) 1 9).get! 1}"
  let a := ofArray #[0xFFFFFFFFFFFFFFFF, 1, 2, 3, 4, 5]
  let c := addLimbs a (ofArray #[1, 0, 0, 0, 0, 0])
  IO.println s!"{c[0]} {c[1]} {c[5]} {c.toArray.size} {(Vector.replicate 3 (7 : UInt64))[2]}"
