import CheckProofs

/-! Build one share of the project and check every proof in it, for GitHub, where two computers split up the work. It runs with `lake env lean --run scripts/CheckShare.lean x86-64`, and the shares are `x86-64` and `rest`.
`shareOf` says which file belongs to which.

What a share's files rest on gets built and checked too, by the same computer. So each share stands on its own, and nobody has to trust that another computer built the same thing. -/

open Lean CheckProofs

def main (args : List String) : IO UInt32 := do
  let some (share, mineToList) := lists.find? fun l => args == [l.1] | throw <| .userError s!"Say which share: {", ".intercalate (lists.map (·.1))}"
  let files ← ourFiles
  let mine := files.filter (shareOf · == share)
  -- A `+` in front says that it's a file.
  let build ← IO.Process.spawn { cmd := "lake", args := #["build"] ++ mine.map (s!"+{·}") }
  unless (← build.wait) = 0 do return 1
  let known ← withImports files mine
  isListed known share mineToList
  -- One import too many, and this computer does the other one's work as well.
  for (other, list) in lists do
    if other != share then if let some file := list.find? known.contains then
      throw <| .userError s!"The share {share} imports {file}, and that's almost everything in the share {other}. Import only what's needed."
  let (said, _) ← checkAll known
  IO.println s!"The share {share} has {mine.size} of our {files.size} files, and the rest of these is what they import. {said}"
  return 0
