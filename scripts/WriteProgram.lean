import Tests.X86.Program

/-! Writes the program `gcd` from `Tests/X86/Program.lean` to the disk: `lake exe program`, and then `./gcd`. -/

open Tests.X86

def main : IO Unit := do
  LeanLean.X86.writeProgram "gcd" Program.main.file
  IO.println s!"There's a new file here, gcd, with {Program.main.file.length} bytes. On Linux with an Intel or AMD chip, run it with ./gcd"
