import LeanLean.X86.MakeProgram
import Tests.X86.LifeStep
import Tests.X86.LifePicture
namespace Life
open LeanLean LeanLean.X86
def main : IO Unit := do
  let mut board := gun
  for _ in [0:840] do
    IO.print board.show
    IO.sleep 50
    board := board.next

compile_program main with 256 MB
#check @main.plays
#print Board.show.room
#print Board.next.room
#print gun.room
#eval main.file.length
#eval LeanLean.X86.writeProgram "/tmp/lt/life" main.file
end Life
