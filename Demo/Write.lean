import Tests.X86.Life

/-! Writes Game of Life from `Tests/X86/Life.lean` to the disk: `lake exe program`, and then `./life`. -/

def main : IO Unit := do
  LeanLean.X86.writeProgram "life" Life.main.file
  IO.println s!"There's a new file here, life, with {Life.main.file.length} bytes. On Linux with an Intel or AMD chip, run it with ./life"
