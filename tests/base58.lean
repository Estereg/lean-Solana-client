import Encoding.Base58
import Encoding.Hex

def main : IO Unit := do
  let mut mismatches := 0
  for i in [0:256] do
    let c := i.toUInt8
    let mut expected : UInt64 := 58
    for h : k in [0:Base58.alphabet.size] do
      if Base58.alphabet[k]'h.upper == c then
        expected := k.toUInt64
    if Base58.value c != expected then
      mismatches := mismatches + 1
  IO.println mismatches
  for pair in #[
    ("", ""),
    ("00", "1"),
    ("0000", "11"),
    ("00000102", "115T"),
    ("68656c6c6f20776f726c64", "StV1DL6CwTryKyV"),
    ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "1thX6LZfHDZZKUs92febYZhYRcXddmzfzF2NvTkPNE"),
    ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "JEKNVnkbo3jma5nREBBJCDoXFVeKkD56V3xKrvRmWxFG")] do
    let (hex, encoded) := pair
    let bytes := Hex.decode hex
    IO.println s!"{Base58.encode bytes == encoded} {Base58.decode encoded == bytes}"
  IO.println s!"{(Base58.decode "10").size} {(Base58.decode "1O").size} {(Base58.decode "1I").size} {(Base58.decode "1l").size}"
