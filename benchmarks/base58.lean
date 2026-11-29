import Encoding.Base58

-- Four fixed 32-byte keys, 120,000 decodes. The result must be unchanged.
def main : IO Unit := do
  let keys := #["1thX6LZfHDZZKUs92febYZhYRcXddmzfzF2NvTkPNE", "JEKNVnkbo3jma5nREBBJCDoXFVeKkD56V3xKrvRmWxFG", "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", "11111111111111111111111111111111"]
  let mut total : UInt64 := 0
  for _ in [0:30000] do
    for key in keys do
      total := total + (Base58.decode key).size.toUInt64
  IO.println total
