import LeanLean.Compiler.Compile

/-! # Layer 5: the heap as machine code for Arm

The same functions as in `Code.lean`, for the other chip. A function for Arm that asks for new memory calls these. -/

namespace LeanLean

compile_def Heap.Raw.find for arm
compile_def Heap.Raw.spot for arm
compile_def Heap.Raw.close for arm
compile_def Heap.look for arm
compile_def Buf.wipe for arm
compile_def Heap.new for arm
compile_def Heap.back for arm
compile_def Heap.make for arm

end LeanLean
