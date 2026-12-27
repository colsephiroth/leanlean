import LeanLean
import Tests.Life

/-! One step of Game of Life as machine code. `Life.lean` makes a program out of it. -/

namespace Life

compile_def sum
compile_def across
compile_def settle
compile_def nextRow
compile_def Board.next

end Life
