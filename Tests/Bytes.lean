import LeanLean.Compiler.Making

/-! Functions that make a `ByteArray`, and functions that go through the bytes of a string. `Tests/X86/Bytes.lean` and `Tests/Arm/Bytes.lean` compile them.

A `ByteArray` is one block: its size, how much room there is, and then the bytes. If nobody else has it, it changes in place. Otherwise the function makes a copy first, and `beside` and `twice` are there for that. -/

namespace Tests.Making.Bytes

/-! ## Making one -/

def three (x : UInt8) : ByteArray := (ByteArray.empty.push x).push x |>.push (x ^^^ 255)
def noBytesAtAll (xs : List Nat) : ByteArray × Nat := (ByteArray.empty, xs.length)
/-- Written out, and with a number in it that isn't there before. -/
def header (kind : UInt8) : ByteArray := ⟨#[137, 80, 78, 71, kind, 10]⟩
def fromList (xs : List UInt8) : ByteArray := xs.toByteArray
/-- It starts with no room at all, so it has to move to a larger block a few times. -/
def fill (n : Nat) (x : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for _ in [0:n] do b := b.push x
  return b
/-- The lowest `n` bytes of a number, with the lowest one first. -/
def lowBytes (n : Nat) (x : UInt64) (b : ByteArray) : ByteArray := match n with
  | 0 => b
  | n + 1 => lowBytes n (x >>> 8) (b.push x.toUInt8Wrapping)
def eightOf (x : UInt64) : ByteArray := lowBytes 8 x ByteArray.empty

/-! ## Changing one -/

def setThere (b : ByteArray) (i : Nat) (h : i < b.size) (x : UInt8) : ByteArray := b.set i x h
set_option linter.panic false in
/-- If there's no such place, nothing happens. -/
def setMaybe (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := b.set! i x
set_option linter.panic false in
/-- Both of them stay, so the second one is a copy. -/
def beside (b : ByteArray) (x : UInt8) : List ByteArray := [b, b.set! 0 x]
def glue (a b : ByteArray) : ByteArray := a ++ b
/-- The same one goes in twice. -/
def twice (b : ByteArray) : ByteArray := b ++ b
/-- Both places may be past the end, and the first one past the second. -/
def between (b : ByteArray) (i j : Nat) : ByteArray := b.extract i j
def halves (b : ByteArray) (n : Nat) : ByteArray × ByteArray := (b.extract 0 n, b.extract n b.size)
set_option linter.panic false in
def backwards (b : ByteArray) : ByteArray := Id.run do
  let mut r := ByteArray.empty
  for i in [0:b.size] do r := r.push b[b.size - 1 - i]!
  return r

/-! ## Looking at one, in a function that makes values -/

def sizeIn (b : ByteArray) : List Nat := [b.size]
def byteMaybe (b : ByteArray) (i : Nat) : Option UInt8 := b[i]?
/-- The sum can be larger than any register. -/
def sumBytes (b : ByteArray) : Nat := Id.run do
  let mut t := 0
  for x in b do t := t + x.toNat
  return t

/-! ## The bytes of a string -/

def spelled (s : String) : ByteArray := s.toUTF8
def line (s : String) : ByteArray := s.toUTF8.push 10
/-- It only looks at the byte in the string, so nothing gets copied. -/
def byteOfText (s : String) (i : Nat) : List UInt8 := if h : i < s.utf8ByteSize then [s.getUTF8Byte ⟨i⟩ h] else []
def countByte (s : String) (c : UInt8) : Nat := Id.run do
  let mut n := 0
  for x in s.toUTF8 do if x == c then n := n + 1
  return n
def hidden (s : String) (key : UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for x in s.toUTF8 do b := b.push (x ^^^ key)
  return b

/-! ## With `IO` -/

def tally (b : ByteArray) (more : List UInt8) : IO ByteArray := do
  let mut r := b
  for x in more do r := r.push x
  return r

end Tests.Making.Bytes
