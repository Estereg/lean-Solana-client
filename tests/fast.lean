import Fast
import Encoding.Hex
import Crypto.Sha256

/-! `lib/Fast.lean` defines, in Lean, the operations `leanc` compiles to
single instructions. Here both are run on the same inputs: what this
prints under the official toolchain is the definitions' answer, and the
compiled program has to print the same, with the processor's own vector
instructions where it has them (and the definitions, compiled, where it
does not). -/

/-- A file of 40 registers with nothing regular about it. -/
def file : ByteArray := Id.run do
  let mut f := ByteArray.emptyWithCapacity 2560
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  for _ in [0:2560] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    f := f.push (x >>> 32).toUInt8
  return f

def digest (f : ByteArray) : String := Hex.encode ((Sha256.hash f).extract 0 12)

def main : IO Unit := do
  let f := file
  IO.println s!"the file: {digest f}"
  -- numbers in byte arrays, in range and across the end
  let mut line := ""
  for o in #[0, 1, 7, 2552, 2553, 2555, 2558, 2559, 2560, 5000] do
    line := line ++ s!" {Fast.le16 f o}/{Fast.le32 f o}/{Fast.le64 f o}"
  IO.println s!"reads:{line}"
  let mut g := f
  g := if h : 5 ≤ g.size then Fast.put16 g 3 0xBEEF else g
  g := if h : 104 ≤ g.size then Fast.put32 g 100 0x01234567 else g
  g := if h : 2560 ≤ g.size then Fast.put64 g 2552 0x0123456789ABCDEF else g
  g := if h : 17 ≤ g.size then Fast.put64 g 9 0xFFFFFFFFFFFFFFFF else g
  g := if h : 25 ≤ g.size then Fast.put32 g 21 0xFFFFFFFF00000000 else g
  g := if h : 2560 ≤ g.size then Fast.put16 g 2558 0x1FFFF else g
  IO.println s!"writes: {digest g}; the original is untouched: {digest f}"
  IO.println s!"high halves: {Fast.mulHi 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF} {Fast.mulHi 0x123456789ABCDEF0 0xFEDCBA9876543210} {Fast.mulHi 3 5} {Fast.mulHi 0x8000000000000000 2}"
  -- the vector operations: by instruction where the processor has them
  let wide := Fast.wide
  let mut v : Vector UInt8 2560 := if h : f.size = 2560 then Fast.lanesOf f h else Vector.replicate 2560 0
  v := if wide then Fast.add32 v 3 1 2 else Fast.keep (Fast.Ref.add32 (Fast.bytes v) 3 1 2) v
  IO.println s!"add32: {digest (Fast.bytes v)}"
  v := if wide then Fast.xor v 4 3 0 else Fast.keep (Fast.Ref.xor (Fast.bytes v) 4 3 0) v
  IO.println s!"xor: {digest (Fast.bytes v)}"
  v := if wide then Fast.ror32 v 5 4 7 else Fast.keep (Fast.Ref.ror32 (Fast.bytes v) 5 4 7) v
  v := if wide then Fast.ror32 v 5 5 16 else Fast.keep (Fast.Ref.ror32 (Fast.bytes v) 5 5 16) v
  v := if wide then Fast.ror32 v 6 5 31 else Fast.keep (Fast.Ref.ror32 (Fast.bytes v) 6 5 31) v
  IO.println s!"ror32: {digest (Fast.bytes v)}"
  v := if wide then Fast.and v 7 6 39 else Fast.keep (Fast.Ref.and (Fast.bytes v) 7 6 39) v
  IO.println s!"and: {digest (Fast.bytes v)}"
  v := if wide then Fast.add16 v 8 7 6 else Fast.keep (Fast.Ref.add16 (Fast.bytes v) 8 7 6) v
  v := if wide then Fast.sub16 v 9 8 5 else Fast.keep (Fast.Ref.sub16 (Fast.bytes v) 9 8 5) v
  IO.println s!"add16, sub16: {digest (Fast.bytes v)}"
  v := if wide then Fast.add64 v 10 9 8 else Fast.keep (Fast.Ref.add64 (Fast.bytes v) 10 9 8) v
  v := if wide then Fast.srl64 v 11 10 13 else Fast.keep (Fast.Ref.srl64 (Fast.bytes v) 11 10 13) v
  v := if wide then Fast.sll64 v 12 11 51 else Fast.keep (Fast.Ref.sll64 (Fast.bytes v) 12 11 51) v
  IO.println s!"add64, srl64, sll64: {digest (Fast.bytes v)}"
  -- in place: a register may be an operand and the result
  v := if wide then Fast.add32 v 12 12 12 else Fast.keep (Fast.Ref.add32 (Fast.bytes v) 12 12 12) v
  v := if wide then Fast.xor v 39 39 0 else Fast.keep (Fast.Ref.xor (Fast.bytes v) 39 39 0) v
  IO.println s!"in place, and the last register: {digest (Fast.bytes v)}"
  let ifma := Fast.ifma
  v := if ifma then Fast.madd52lo v 13 12 11 10 else Fast.keep (Fast.Ref.madd52lo (Fast.bytes v) 13 12 11 10) v
  v := if ifma then Fast.madd52hi v 14 13 9 8 else Fast.keep (Fast.Ref.madd52hi (Fast.bytes v) 14 13 9 8) v
  IO.println s!"madd52lo, madd52hi: {digest (Fast.bytes v)}"
  v := if wide then Fast.move v 15 14 else Fast.keep (Fast.Ref.move (Fast.bytes v) 15 14) v
  v := if wide then Fast.set32 v 16 (Fast.le64 f 77) else Fast.keep (Fast.Ref.set32 (Fast.bytes v) 16 (Fast.le64 f 77)) v
  v := if wide then Fast.add32x3 v 17 16 15 14 else Fast.keep (Fast.Ref.add32x3 (Fast.bytes v) 17 16 15 14) v
  v := if wide then Fast.xorRor32 v 18 17 3 12 else Fast.keep (Fast.Ref.xorRor32 (Fast.bytes v) 18 17 3 12) v
  v := if wide then Fast.xorRor32 v 18 18 2 7 else Fast.keep (Fast.Ref.xorRor32 (Fast.bytes v) 18 18 2 7) v
  IO.println s!"move, set32, add32x3, xorRor32: {digest (Fast.bytes v)}"
  v := if wide then Fast.unpackLow32 v 19 18 17 else Fast.keep (Fast.Ref.unpackLow32 (Fast.bytes v) 19 18 17) v
  v := if wide then Fast.unpackHigh32 v 20 18 17 else Fast.keep (Fast.Ref.unpackHigh32 (Fast.bytes v) 20 18 17) v
  v := if wide then Fast.unpackLow64 v 21 20 19 else Fast.keep (Fast.Ref.unpackLow64 (Fast.bytes v) 21 20 19) v
  v := if wide then Fast.unpackHigh64 v 22 20 19 else Fast.keep (Fast.Ref.unpackHigh64 (Fast.bytes v) 22 20 19) v
  v := if wide then Fast.shuffle128 v 23 22 21 0x88 else Fast.keep (Fast.Ref.shuffle128 (Fast.bytes v) 23 22 21 0x88) v
  v := if wide then Fast.shuffle128 v 24 22 21 0xDD else Fast.keep (Fast.Ref.shuffle128 (Fast.bytes v) 24 22 21 0xDD) v
  v := if wide then Fast.shuffle128 v 24 24 23 0x1B else Fast.keep (Fast.Ref.shuffle128 (Fast.bytes v) 24 24 23 0x1B) v
  v := if wide then Fast.unpackLow32 v 19 19 20 else Fast.keep (Fast.Ref.unpackLow32 (Fast.bytes v) 19 19 20) v
  IO.println s!"interleaving and picking quarters: {digest (Fast.bytes v)}"
  v := if wide then Fast.quarter32 v 25 26 27 28 3 4 else Fast.keep (Fast.Ref.quarter32 (Fast.bytes v) 25 26 27 28 3 4) v
  v := if wide then Fast.quarter32 v 28 25 26 27 39 0 else Fast.keep (Fast.Ref.quarter32 (Fast.bytes v) 28 25 26 27 39 0) v
  IO.println s!"the quarter-round: {digest (Fast.bytes v)}"
  IO.println s!"and the file they started from: {digest f}"
  -- SHA-256's compression function: the processor's instructions against the definition, on blocks that
  -- begin at every alignment
  let mut agree := true
  let mut states := ByteArray.empty
  for start in [0:19] do
    let st := Fast.Ref.sha256Blocks (f.extract (3 * start) (3 * start + 32)) f (64 + start) (1 + start % 4)
    let quick := if Fast.sha then Fast.sha256Blocks (f.extract (3 * start) (3 * start + 32)) f (64 + start) (1 + start % 4) else st
    if quick != st then
      agree := false
    states := states ++ st
  IO.println s!"sha256Blocks: {Hex.encode (states.extract 0 32)}..., the instructions agree: {agree}"
  -- comparing where the bytes lie
  let mut verdicts := ""
  for o in #[0, 1, 63, 64, 1000, 2500, 2559] do
    for n in #[0, 1, 7, 8, 9, 31, 64, 65] do
      let piece := (f.extract o (o + n)).push 9
      let moved := (ByteArray.empty.push 1) ++ piece
      verdicts := verdicts ++ (if Fast.sameAt f o moved 1 n then "s" else "d") ++ (if Fast.sameAt f o moved 2 n then "s" else "d")
  IO.println s!"sameAt: {verdicts}"
  -- remembering: whatever is recalled is what was noted, and noting returns its value
  let key := Sha256.hash f
  let first := if Fast.remembered key != 0 then Fast.remembered key else Fast.remember key 41
  let again := if Fast.remembered key != 0 then Fast.remembered key else Fast.remember key 41
  IO.println s!"noted and recalled: {first} {again}"
  -- runs of zeros and of anything else, from every position of an array that has both, long and short
  let mut runs := ByteArray.emptyWithCapacity 600
  for i in [0:600] do
    runs := runs.push (if i % 97 < 40 || (i > 300 && i < 420) || i % 7 == 3 then 0 else (i % 251 + 1).toUInt8)
  let mut total := 0
  let mut wrong := 0
  for i in [0:600] do
    for stop in #[i, i + 1, i + 5, i + 16, i + 17, i + 40, 600, 700] do
      let mut zeros := 0
      while i + zeros < stop && i + zeros < 600 && runs[i + zeros]! == 0 do
        zeros := zeros + 1
      let mut others := 0
      while i + others < stop && i + others < 600 && runs[i + others]! != 0 do
        others := others + 1
      if Fast.zeroRun runs i stop != zeros || Fast.plainRun runs i stop != others then
        wrong := wrong + 1
      total := total + zeros + 3 * others
  IO.println s!"zeroRun and plainRun: {total} over every position, {wrong} wrong"
