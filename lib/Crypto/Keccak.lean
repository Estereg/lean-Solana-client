import Fast

/-!
# Keccak-256

The hash Ethereum uses (the original Keccak padding, not SHA-3's). Programs
on Solana reach it through a system call, mostly to check Ethereum-style
signatures and Merkle proofs.

The state is 25 words of 64 bits; each round mixes columns (θ), rotates and
moves words (ρ, π), combines rows (χ) and adds a constant (ι). Input is
absorbed 136 bytes at a time.
-/

namespace Keccak

def roundConstants : Vector UInt64 24 := #v[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- How far each word is rotated, and where it goes, in the order the words are visited. -/
def rotations : Vector UInt64 24 := #v[1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44]
def places : Vector Nat 24 := #v[10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1]

@[inline] def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- One round over the 25 words, with its constant. -/
def round (state : Vector UInt64 25) (constant : UInt64) : Vector UInt64 25 := Id.run do
  let mut a := state
  -- θ: each word takes the parity of two neighbouring columns
  let mut c : Vector UInt64 5 := Vector.replicate 5 0
  for h : x in [0:5] do
    have : x < 5 := h.upper
    c := c.set x (a[x]'(by omega) ^^^ a[x + 5]'(by omega) ^^^ a[x + 10]'(by omega) ^^^ a[x + 15]'(by omega) ^^^ a[x + 20]'(by omega))
  for h : x in [0:5] do
    have : x < 5 := h.upper
    let d := c[(x + 4) % 5]'(by omega) ^^^ rotl (c[(x + 1) % 5]'(by omega)) 1
    for h : y in [0:5] do
      have : y < 5 := h.upper
      a := a.set (x + 5 * y) (a[x + 5 * y]'(by omega) ^^^ d) (by omega)
  -- ρ and π: rotate each word and move it
  let mut carried := a[1]
  for h : i in [0:24] do
    have : i < 24 := h.upper
    let to := places[i] % 25
    let next := a[to]'(by omega)
    a := a.set to (rotl carried rotations[i]) (by omega)
    carried := next
  -- χ: each word is combined with the next two of its row
  for h : y in [0:5] do
    have : y < 5 := h.upper
    let r0 := a[5 * y]'(by omega)
    let r1 := a[5 * y + 1]'(by omega)
    let r2 := a[5 * y + 2]'(by omega)
    let r3 := a[5 * y + 3]'(by omega)
    let r4 := a[5 * y + 4]'(by omega)
    a := a.set (5 * y) (r0 ^^^ (~~~r1 &&& r2)) (by omega)
    a := a.set (5 * y + 1) (r1 ^^^ (~~~r2 &&& r3)) (by omega)
    a := a.set (5 * y + 2) (r2 ^^^ (~~~r3 &&& r4)) (by omega)
    a := a.set (5 * y + 3) (r3 ^^^ (~~~r4 &&& r0)) (by omega)
    a := a.set (5 * y + 4) (r4 ^^^ (~~~r0 &&& r1)) (by omega)
  -- ι
  return a.set 0 (a[0] ^^^ constant)

/-- The permutation: 24 rounds. -/
def permute (state : Vector UInt64 25) : Vector UInt64 25 := Id.run do
  let mut a := state
  for constant in roundConstants do
    a := round a constant
  return a

/-- The sponge: `data`, padded from the byte `pad` on, is mixed in `rate` bytes at a time, and `count`
bytes are taken out. Keccak-256 is pad 1, rate 136; SHA3-512 pad 6, rate 72; SHAKE256 pad 0x1f, rate 136. -/
def sponge (data : ByteArray) (pad : UInt8) (rate count : Nat) : ByteArray := Id.run do
  let mut padded := data.push pad
  while padded.size % rate != 0 do
    padded := padded.push 0
  if h : 0 < padded.size then
    padded := padded.set (padded.size - 1) (padded[padded.size - 1] ||| 0x80)
  let mut state : Vector UInt64 25 := Vector.replicate 25 0
  -- (no more than the state holds)
  let words := min 25 (rate / 8)
  let mut o := 0
  while o < padded.size do
    for h : i in [0:words] do
      have : i < words := h.upper
      state := state.set i (state[i]'(by omega) ^^^ Fast.le64 padded (o + 8 * i)) (by omega)
    state := permute state
    o := o + rate
  let mut out := ByteArray.emptyWithCapacity count
  while out.size < count do
    for h : i in [0:min rate 200] do
      have : i < min rate 200 := h.upper
      if out.size < count then
        out := out.push (state[i / 8]'(by omega) >>> (8 * (i % 8)).toUInt64).toUInt8
    if out.size < count then
      state := permute state
  return out

/-- Keccak-256 of `data`: 32 bytes. -/
def hash (data : ByteArray) : ByteArray := sponge data 0x01 136 32

end Keccak
