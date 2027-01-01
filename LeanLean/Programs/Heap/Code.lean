import LeanLean.Compiler.Compile

/-! # Layer 5: the heap as machine code

The heap's own functions are ordinary Lean, from `Runtime/Alloc/Heap.lean`, and here `compile_def` compiles them like anybody else's. So there's a proof about the machine code that
hands out memory and takes it back, and no program has to trust it. Every function that asks for new memory calls these.

Only one thing is left to whoever starts a program: the first big block has to come from somewhere, and `Heap.make` turns that into a heap. -/

namespace LeanLean

compile_def Heap.Raw.find
compile_def Heap.Raw.spot
compile_def Heap.Raw.close
compile_def Heap.look
compile_def Buf.wipe
compile_def Heap.new
compile_def Heap.back
compile_def Heap.make

end LeanLean
