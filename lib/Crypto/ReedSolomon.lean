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

/-- `expTable[i]` is 2 to the power `i`, for `i` up to 509 so that two logarithms can be added without
reducing (and zero above, where no sum of two reaches). -/
def expTable : ByteArray := Id.run do
  let mut t := Fast.zeroed 512 512
  let mut x : UInt8 := 1
  for i in [0:255] do
    t := t.set! i x
    t := t.set! (i + 255) x
    x := (x <<< 1) ^^^ (if x >= 128 then 29 else 0)
  return t

/-- `logTable[x]` is the power of 2 that gives `x`. -/
def logTable : ByteArray := Id.run do
  let mut t := Fast.zeroed 256 256
  for i in [0:255] do
    t := t.set! expTable[i]!.toNat i.toUInt8
  return t

def mul (a b : UInt8) : UInt8 :=
  if a == 0 || b == 0 then 0 else expTable[logTable[a.toNat]!.toNat + logTable[b.toNat]!.toNat]!

def inv (a : UInt8) : UInt8 := expTable[255 - logTable[a.toNat]!.toNat]!

def pow (a : UInt8) (n : Nat) : UInt8 :=
  if n == 0 then 1 else if a == 0 then 0 else expTable[(logTable[a.toNat]!.toNat * (n % 255)) % 255]!

/-! A matrix is an array of its rows. -/

/-- Entry `(r, c)` of a matrix (zero where there is none). -/
def entry (m : Array ByteArray) (r c : Nat) : UInt8 :=
  if r < m.size then (Fast.byte m[r]! c).toUInt8 else 0

/-- A row times `f`. -/
def scaleRow (row : ByteArray) (f : UInt8) : ByteArray := Id.run do
  let mut out := row
  for c in [0:row.size] do
    out := out.set! c (mul out[c]! f)
  return out

/-- `row` plus `f` times `other` (a row as long). -/
def addRow (row other : ByteArray) (f : UInt8) : ByteArray := Id.run do
  if other.size < row.size then
    return row
  let mut out := row
  for c in [0:row.size] do
    out := out.set! c (out[c]! ^^^ mul f other[c]!)
  return out

/-- The inverse of a square matrix. Empty if it has none. -/
def invert (m : Array ByteArray) : Array ByteArray := Id.run do
  let n := m.size
  -- Gauss–Jordan on [m | identity]
  let mut a : Array ByteArray := Array.emptyWithCapacity n
  for r in [0:n] do
    let row := m[r]!
    if row.size != n then
      return Array.emptyWithCapacity 0
    a := a.push ((row ++ Fast.zeroed n n).set! (n + r) 1)
  for col in [0:n] do
    -- find a row with a non-zero entry in this column and bring it up
    let mut pivot := col
    while pivot < n && entry a pivot col == 0 do
      pivot := pivot + 1
    if pivot >= n then
      return Array.emptyWithCapacity 0
    let top := a[pivot]!
    a := (a.set! pivot a[col]!).set! col top
    let row := scaleRow top (inv (entry a col col))
    a := a.set! col row
    for r in [0:n] do
      let f := entry a r col
      if r != col && f != 0 then
        a := a.set! r (addRow a[r]! row f)
  let mut out : Array ByteArray := Array.emptyWithCapacity n
  for r in [0:n] do
    out := out.push (a[r]!.extract n (2 * n))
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

/-- Adds `coefficient` × `piece` into `acc`, byte by byte. The products of the
coefficient with all 256 byte values are tabulated first, so each byte costs one lookup. -/
def accumulate (acc piece : ByteArray) (coefficient : UInt8) : ByteArray := Id.run do
  if coefficient == 0 || acc.size < piece.size then
    return acc
  let shift := logTable[coefficient.toNat]!.toNat
  let mut products := (ByteArray.emptyWithCapacity 256).push 0
  for x in [1:256] do
    products := products.push expTable[shift + logTable[x]!.toNat]!
  let mut out := acc
  for i in [0:piece.size] do
    out := out.set! i (out[i]! ^^^ products[piece[i]!.toNat]!)
  return out

/-- `acc` plus the pieces, each times its byte of `row`. -/
def combine (row : ByteArray) (pieces : Array ByteArray) (acc : ByteArray) : ByteArray := Id.run do
  if pieces.size < row.size then
    return acc
  let mut out := acc
  for k in [0:row.size] do
    out := accumulate out pieces[k]! row[k]!
  return out

/-- The matrix for Solana's sets of 32 data and 32 coding shreds, computed once. -/
def matrix3264 : Array ByteArray := matrix 32 64

/-- Fills in the missing pieces. `pieces` has `total` entries, the first
`data` of them the data, all of one size; missing ones are empty. Returns
all `total` pieces, or an empty array if fewer than `data` are present.
With `coding` unset only the data pieces are filled in. -/
def reconstruct (data total : Nat) (pieces : Array ByteArray) (coding : Bool) : Array ByteArray := Id.run do
  let m := if data == 32 && total == 64 then matrix3264 else matrix data total
  if data == 0 || data > total || m.size < total || pieces.size < total then
    return Array.emptyWithCapacity 0
  -- the first `data` pieces there are, and the rows of the matrix that made them
  let mut found : Array ByteArray := Array.emptyWithCapacity data
  let mut rows : Array ByteArray := Array.emptyWithCapacity data
  let mut size := 0
  for i in [0:total] do
    if pieces[i]!.size != 0 && found.size < data then
      found := found.push pieces[i]!
      rows := rows.push m[i]!
      size := pieces[i]!.size
  if found.size < data then
    return Array.emptyWithCapacity 0
  -- those rows, inverted, give the data back
  let decode := invert rows
  if decode.size < data then
    return Array.emptyWithCapacity 0
  let zero := Fast.zeroed size size
  let mut out := pieces
  for j in [0:data] do
    if out[j]!.size == 0 then
      out := out.set! j (combine decode[j]! found zero)
  for j in [data:total] do
    if coding && out[j]!.size == 0 then
      out := out.set! j (combine m[j]! out zero)
  return out

end ReedSolomon
