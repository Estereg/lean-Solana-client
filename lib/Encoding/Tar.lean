import Solana.Wire

/-!
# Tar archives

An archive is a sequence of 512-byte blocks: for each file a header block,
then the file's bytes padded to a whole number of blocks; two blocks of
zeros end it. This reads headers; the caller walks the stream.

A snapshot's account files can exceed the 8 GiB that eleven octal digits can
express, so the size is also read in GNU's binary form.
-/

namespace Tar

structure Header where
  /-- 0 = not a valid header, 1 = a file, 2 = something to skip (a directory, a link, an extension record), 3 = the end of the archive -/
  kind : Nat
  name : String
  size : Nat
  deriving Inhabited

def invalid : Header := ⟨0, "", 0⟩

/-- No file is larger than this (256 TiB); a header that says otherwise is not valid. -/
def maxSize : Nat := 0x1000000000000

/-- An octal number in a field of `n` bytes, ended by a space or a zero byte. -/
def octal (b : ByteArray) (o n : Nat) (h : o + n ≤ b.size) : Nat := Id.run do
  let mut v : UInt64 := 0
  for h : i in [0:n] do
    have : i < n := h.upper
    let c := b[o + i]'(by omega)
    if c >= 48 && c <= 55 then
      v := v * 8 + (c - 48).toUInt64
    else if c != 32 || v != 0 then
      return v.toNat
  return v.toNat

/-- A size field: octal, or, if its first byte has the top bit set, a big-endian binary number. -/
def number (b : ByteArray) (o n : Nat) (h : 0 < n ∧ o + n ≤ b.size) : Nat := Id.run do
  if b[o]'(by omega) &&& 0x80 == 0 then
    return octal b o n h.2
  let mut v := (b[o]'(by omega) &&& 0x7F).toNat
  for h : i in [1:n] do
    have : i < n := h.upper
    if v > maxSize then
      return v
    v := v * 256 + (b[o + i]'(by omega)).toNat
  return v

/-- The text in a field of at most `n` bytes, up to the first zero byte. -/
def text (b : ByteArray) (o n : Nat) (h : o + n ≤ b.size) : String := Id.run do
  let mut stop := o
  for h : i in [o:o + n] do
    have : i < o + n := h.upper
    if b[i]'(by omega) == 0 then
      break
    stop := i + 1
  return String.fromUTF8! (b.extract o stop)

/-- Reads the header block at `o`; the block must be there (`o + 512 ≤ b.size`). -/
def header (b : ByteArray) (o : Nat) : Header := Id.run do
  if h : 512 ≤ b.size ∧ o ≤ b.size - 512 then
    -- the checksum is the sum of the block's bytes with the checksum field itself read as spaces
    let mut sum : UInt64 := 0
    let mut zero := true
    for h : i in [0:512] do
      have : i < 512 := h.upper
      let c := b[o + i]'(by omega)
      if c != 0 then
        zero := false
      sum := sum + (if i >= 148 && i < 156 then 32 else c.toUInt64)
    if zero then
      return ⟨3, "", 0⟩
    let size := number b (o + 124) 12 (by omega)
    if octal b (o + 148) 8 (by omega) != sum.toNat || size > maxSize then
      return invalid
    let kind := b[o + 156]'(by omega)
    let short := text b o 100 (by omega)
    -- the "ustar" format keeps the front of a long path in a second field
    let front := if Wire.eqAt b (o + 257) "ustar".toUTF8 0 5 && b[o + 345]'(by omega) != 0 && b[o + 263]'(by omega) == 48 then text b (o + 345) 155 (by omega) ++ "/" else ""
    if kind == 48 || kind == 0 then
      return ⟨1, front ++ short, size⟩
    -- directories and links carry no bytes; everything else (long names, extended attributes) is skipped with its content
    return ⟨2, front ++ short, if kind >= 49 && kind <= 54 then 0 else size⟩
  else
    return invalid

/-- How many bytes a file of `size` bytes takes in the archive after its header. -/
def padded (size : Nat) : Nat :=
  let a := min size maxSize + 511
  a - a % 512

end Tar
