/-! # Base58 (Bitcoin alphabet), the encoding Solana uses for public keys -/

namespace Base58

def alphabet : ByteArray := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toUTF8

theorem alphabet_size : alphabet.size = 58 := by decide

def encode (data : ByteArray) : String := Id.run do
  let mut zeros := 0
  for h : i in [0:data.size] do
    if data[i]'h.upper != 0 then
      break
    zeros := zeros + 1
  -- repeated multiply-by-256-and-add over little-endian base-58 digits
  let mut digits : Array UInt64 := Array.emptyWithCapacity 48
  for byte in data do
    let mut carry := byte.toUInt64
    let mut ds : Vector UInt64 digits.size := ⟨digits, rfl⟩
    for h : j in [0:ds.size] do
      let v := ds[j]'h.upper * 256 + carry
      ds := ds.set j (v % 58) h.upper
      carry := v / 58
    digits := ds.toArray
    while carry > 0 do
      digits := digits.push (carry % 58)
      carry := carry / 58
  let mut out := ByteArray.emptyWithCapacity (data.size + digits.size)
  for _ in [0:zeros] do
    out := out.push 49
  for h : i in [0:digits.size] do
    have : i < digits.size := h.upper
    out := out.push (alphabet[(digits[digits.size - 1 - i]'(by omega) % 58).toNat]'(by rw [alphabet_size]; exact UInt64.toNat_mod_lt _ (by decide)))
  return String.fromUTF8! out

/-- The alphabet index of an ASCII byte, or 58 for an invalid byte. -/
def value (c : UInt8) : UInt64 :=
  if c >= 49 && c <= 57 then c.toUInt64 - 49
  else if c >= 65 && c <= 72 then c.toUInt64 - 56
  else if c >= 74 && c <= 78 then c.toUInt64 - 57
  else if c >= 80 && c <= 90 then c.toUInt64 - 58
  else if c >= 97 && c <= 107 then c.toUInt64 - 64
  else if c >= 109 && c <= 122 then c.toUInt64 - 65
  else 58

/-- Decodes Base58 text. Returns an empty array if a character is not in the alphabet. -/
def decode (text : String) : ByteArray := Id.run do
  let chars := text.toUTF8
  let mut zeros := 0
  for h : i in [0:chars.size] do
    if chars[i]'h.upper != 49 then
      break
    zeros := zeros + 1
  -- repeated multiply-by-58-and-add over little-endian bytes
  let mut bytes : Array UInt64 := Array.emptyWithCapacity 40
  for c in chars do
    let mut carry := value c
    if carry == 58 then
      return ByteArray.empty
    let mut bs : Vector UInt64 bytes.size := ⟨bytes, rfl⟩
    for h : j in [0:bs.size] do
      let v := bs[j]'h.upper * 58 + carry
      bs := bs.set j (v &&& 0xFF) h.upper
      carry := v >>> 8
    bytes := bs.toArray
    while carry > 0 do
      bytes := bytes.push (carry &&& 0xFF)
      carry := carry >>> 8
  let mut out := ByteArray.emptyWithCapacity chars.size
  for _ in [0:zeros] do
    out := out.push 0
  for h : i in [0:bytes.size] do
    have : i < bytes.size := h.upper
    out := out.push (bytes[bytes.size - 1 - i]'(by omega)).toUInt8
  return out

end Base58
