import LeanLean
import Demo.Life

/-! The gun and one step of Game of Life as machine code. `Program.lean` makes a program out of it. -/

namespace Life

compile_def sum
compile_def across
compile_def settle
compile_def nextRow
compile_def Board.next
compile_def gun

end Life
