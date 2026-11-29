import Fast

/-!
# Reed–Solomon erasure coding over GF(2⁸)

Given `data` equal-sized pieces, compute `total - data` more such that any
`data` of the `total` are enough to rebuild all of them. Solana sends every
32 data shreds with 32 coding shreds made this way.

Each byte position is treated separately: the `data` bytes at that position
are a vector over the field with 256 elements, and each coded byte is a
fixed linear combination of them. The combinations are the rows of a matrix
built so that every square sub-matrix of rows is invertible: start from a
Vandermonde matrix (row `r` is 1, r, r², …) and multiply by the inverse of
its top square, which turns the first `data` rows into the identity, so the
data pieces are sent unchanged.

Arithmetic follows the `reed-solomon-erasure` crate, which Solana uses:
the field is built on the polynomial x⁸ + x⁴ + x³ + x² + 1 with generator 2.
-/

namespace ReedSolomon

theorem byte_lt (x : UInt8) : x.toNat < 256 := x.toNat_lt

/-- `expTable[i]` is 2 to the power `i`, for `i` up to 509 so that two logarithms can be added without
reducing (and zero above, where no sum of two reaches). -/
def expTable : Vector UInt8 512 := Id.run do
  let mut t : Vector UInt8 512 := Vector.replicate 512 0
  let mut x : UInt8 := 1
  for h : i in [0:255] do
    have : i < 512 := by have : i < 255 := h.upper; omega
    have : i + 255 < 512 := by have : i < 255 := h.upper; omega
    t := t.set i x
    t := t.set (i + 255) x
    x := (x <<< 1) ^^^ (if x >= 128 then 29 else 0)
  return t

/-- `logTable[x]` is the power of 2 that gives `x`. -/
def logTable : Vector UInt8 256 := Id.run do
  let mut t : Vector UInt8 256 := Vector.replicate 256 0
  for h : i in [0:255] do
    have : i < 512 := by have : i < 255 := h.upper; omega
    t := t.set expTable[i].toNat i.toUInt8 (byte_lt _)
  return t

@[inline] def log (a : UInt8) : Nat := (logTable[a.toNat]'(byte_lt a)).toNat

theorem log_lt (a : UInt8) : log a < 256 := byte_lt _

def mul (a b : UInt8) : UInt8 :=
  if a == 0 || b == 0 then 0 else expTable[log a + log b]'(by have := log_lt a; have := log_lt b; omega)

def inv (a : UInt8) : UInt8 := expTable[255 - log a]'(by omega)

def pow (a : UInt8) (n : Nat) : UInt8 :=
  if n == 0 then 1 else if a == 0 then 0 else expTable[(log a * (n % 255)) % 255]'(by omega)

/-! A matrix is an array of its rows. -/

/-- Entry `(r, c)` of a matrix (zero where there is none). -/
def entry (m : Array ByteArray) (r c : Nat) : UInt8 :=
  if h : r < m.size then (Fast.byte m[r] c).toUInt8 else 0

/-- A row of `w` times `f`. -/
def scaleRow (w : Nat) (row : Vector UInt8 w) (f : UInt8) : Vector UInt8 w := Id.run do
  let mut out := row
  for h : c in [0:w] do
    have : c < w := h.upper
    out := out.set c (mul out[c] f)
  return out

/-- `row` plus `f` times `other`. -/
def addRow (w : Nat) (row other : Vector UInt8 w) (f : UInt8) : Vector UInt8 w := Id.run do
  let mut out := row
  for h : c in [0:w] do
    have : c < w := h.upper
    out := out.set c (out[c] ^^^ mul f other[c])
  return out

/-- The inverse of a square matrix. Empty if it has none. -/
def invert (m : Array ByteArray) : Array ByteArray := Id.run do
  let n := m.size
  -- Gauss–Jordan on [m | identity], in rows of 2n
  let mut a : Vector (Vector UInt8 (2 * n)) n := Vector.replicate n (Vector.replicate (2 * n) 0)
  for hr : r in [0:n] do
    have : r < n := hr.upper
    have : r < m.size := by omega
    have : n + r < 2 * n := by omega
    let row := m[r]
    if h : row.size = n then
      let mut wide : Vector UInt8 (2 * n) := Vector.replicate (2 * n) 0
      for hc : c in [0:n] do
        have : c < n := hc.upper
        have : c < 2 * n := by omega
        have : c < row.size := by omega
        wide := wide.set c row[c]
      a := a.set r (wide.set (n + r) 1)
    else
      return Array.emptyWithCapacity 0
  for hc : col in [0:n] do
    have : col < n := hc.upper
    have : col < 2 * n := by omega
    -- find a row with a non-zero entry in this column and bring it up
    let mut pivot := n
    for hr : r in [col:n] do
      have : r < n := hr.upper
      if a[r][col] != 0 then
        pivot := r
        break
    if hp : pivot < n then
      let top := a[pivot]
      a := (a.set pivot a[col]).set col top
      let row := scaleRow (2 * n) top (inv top[col])
      a := a.set col row
      for hr : r in [0:n] do
        have : r < n := hr.upper
        let f := a[r][col]
        if r != col && f != 0 then
          a := a.set r (addRow (2 * n) a[r] row f)
    else
      return Array.emptyWithCapacity 0
  -- the right half
  let mut out : Array ByteArray := Array.emptyWithCapacity n
  for hr : r in [0:n] do
    have : r < n := hr.upper
    let mut b := ByteArray.emptyWithCapacity n
    for hc : c in [n:2 * n] do
      have : c < 2 * n := hc.upper
      b := b.push a[r][c]
    out := out.push b
  return out

/-- The `total` × `data` encoding matrix: the identity on top, the coding rows below. -/
def matrix (data total : Nat) : Array ByteArray := Id.run do
  let mut top : Array ByteArray := Array.emptyWithCapacity data
  for r in [0:data] do
    let mut row := ByteArray.emptyWithCapacity data
    for c in [0:data] do
      row := row.push (pow r.toUInt8 c)
    top := top.push row
  let topInverse := invert top
  let mut m : Array ByteArray := Array.emptyWithCapacity total
  for r in [0:total] do
    let mut row := ByteArray.emptyWithCapacity data
    for c in [0:data] do
      let mut x : UInt8 := 0
      for k in [0:data] do
        x := x ^^^ mul (pow r.toUInt8 k) (entry topInverse k c)
      row := row.push x
    m := m.push row
  return m

/-- Adds `coefficient` × `piece` into `sum` (`n` bytes), byte by byte. The products of the
coefficient with all 256 byte values are tabulated first, so each byte costs one lookup. -/
def accumulate (n : Nat) (sum : Vector UInt8 n) (piece : ByteArray) (coefficient : UInt8) : Vector UInt8 n := Id.run do
  if coefficient == 0 then
    return sum
  if h : piece.size ≤ n then
    let shift := log coefficient
    have : shift < 256 := log_lt coefficient
    let logs := logTable
    let exps := expTable
    let mut products : Vector UInt8 256 := Vector.replicate 256 0
    for hx : x in [1:256] do
      have : x < 256 := hx.upper
      let l := logs[x].toNat
      have : shift + l < 512 := by have : l < 256 := byte_lt _; omega
      products := products.set x exps[shift + l]
    let mut out := sum
    for hi : i in [0:piece.size] do
      have : i < piece.size := hi.upper
      have : i < n := by omega
      out := out.set i (out[i] ^^^ products[piece[i].toNat]'(byte_lt _))
    return out
  else
    return sum

/-- The pieces, each times its byte of `row`, added up: `size` bytes. (The sum is a vector of that
length until it is complete.) -/
def combine (row : ByteArray) (pieces : Array ByteArray) (size : Nat) : ByteArray := Id.run do
  let mut sum : Vector UInt8 size := Vector.replicate size 0
  if h : row.size ≤ pieces.size then
    for hk : k in [0:row.size] do
      have : k < row.size := hk.upper
      have : k < pieces.size := by omega
      sum := accumulate size sum pieces[k] row[k]
  let mut out := ByteArray.emptyWithCapacity size
  for h : i in [0:size] do
    have : i < size := h.upper
    out := out.push sum[i]
  return out

/-- The matrix for Solana's sets of 32 data and 32 coding shreds, computed once. -/
def matrix3264 : Array ByteArray := matrix 32 64

/-- Fills in the missing pieces. `pieces` has `total` entries, the first
`data` of them the data, all of one size; missing ones are empty. Returns
all `total` pieces, or an empty array if fewer than `data` are present.
With `coding` unset only the data pieces are filled in. -/
def reconstruct (data total : Nat) (pieces : Array ByteArray) (coding : Bool) : Array ByteArray := Id.run do
  let m := if data == 32 && total == 64 then matrix3264 else matrix data total
  if h : data > 0 ∧ data ≤ total ∧ total ≤ m.size ∧ total ≤ pieces.size then
    -- the first `data` pieces there are, and the rows of the matrix that made them
    let mut found : Array ByteArray := Array.emptyWithCapacity data
    let mut rows : Array ByteArray := Array.emptyWithCapacity data
    let mut size := 0
    for hi : i in [0:total] do
      have : i < total := hi.upper
      have : i < pieces.size := by omega
      have : i < m.size := by omega
      if pieces[i].size != 0 && found.size < data then
        found := found.push pieces[i]
        rows := rows.push m[i]
        size := pieces[i].size
    if found.size < data then
      return Array.emptyWithCapacity 0
    -- those rows, inverted, give the data back
    let decode := invert rows
    if hd : data ≤ decode.size then
      let mut out : Vector ByteArray pieces.size := ⟨pieces, rfl⟩
      for hj : j in [0:data] do
        have : j < data := hj.upper
        have : j < pieces.size := by omega
        have : j < decode.size := by omega
        if out[j].size == 0 then
          out := out.set j (combine decode[j] found size)
      for hj : j in [data:total] do
        have : j < total := hj.upper
        have : j < pieces.size := by omega
        have : j < m.size := by omega
        if coding && out[j].size == 0 then
          out := out.set j (combine m[j] out.toArray size)
      return out.toArray
    else
      return Array.emptyWithCapacity 0
  else
    return Array.emptyWithCapacity 0

end ReedSolomon
