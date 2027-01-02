import Explorer.Command
import MachineCode

/-! LeanLean has two functions that read and write memory, and only its own compiler can make code for them. For Lean's compiler they come from somewhere else, so a program that has LeanLean in it doesn't link without them. This one
never calls them. -/

set_option linter.panic false in
@[export leanlean_read] def noRead (_ : Nat) : Nat := panic! "only code that LeanLean compiled can read memory"
set_option linter.panic false in
@[export leanlean_write] def noWrite (_ : Nat) : Nat := panic! "only code that LeanLean compiled can write memory"

unsafe def main (args : List String) : IO UInt32 := Explorer.command args machineCode
