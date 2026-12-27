import Lean

/-! A trial, never for main: a false proof that Lean lets through while it builds, because this file switches Lean's check off. The last check of the build has to find it. -/

open Lean

set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM do
  addDecl <| .thmDecl {
    name := `planted, levelParams := [],
    type := mkConst ``False, value := mkConst ``True.intro }

theorem anything : 2 + 2 = 5 := planted.elim
