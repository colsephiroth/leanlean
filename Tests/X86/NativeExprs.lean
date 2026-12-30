import Tests.X86.Exprs
import LeanLean.Programs.X86.Native

/-! A normal Lean program hands Lean's own names, levels and expressions to the proved bytes. Some of them were made while the program runs, some are in the program's file from the start, and some come from the part of Lean
that's written in C++. The claims say that the number in each cell is the one that Lean's own function gives, so this also looks if that's true for all of these. It's part of `lake exe native`.

`use_compiled` says no to these types, because there's a `Nat` in them, and that can be too big for a word. The functions here never look at one, so `run_code` calls them. -/

namespace Tests.Exprs
open LeanLean Compile Lean

run_code isHave.code in "uint8_t (*)(lean_object*)" "CODE(#1)" def isHave' (e : @& Expr) : Bool := isHave e
run_code hasFVar.code in "uint8_t (*)(lean_object*)" "CODE(#1)" def hasFVar' (e : @& Expr) : Bool := hasFVar e
run_code bothData.code in "uint64_t (*)(lean_object*)" "CODE(#1)" def bothData' (e : @& Expr) : UInt64 := bothData e
run_code hashOf.code in "uint64_t (*)(lean_object*)" "CODE(#1)" def hashOf' (n : @& Name) : UInt64 := hashOf n
run_code ups.code in "uint64_t (*)(lean_object*, uint64_t)" "CODE(#1, #2)" def ups' (l : @& Level) (n : UInt64) : UInt64 := ups l n

/-! ## The same value, made once more

Each of these runs every constructor again, so Lean works out all the numbers again too. -/

def nameAgain : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (nameAgain p) s
  | .num p i => .num (nameAgain p) i
def levelAgain : Level → Level
  | .zero => .zero
  | .succ a => .succ (levelAgain a)
  | .max a b => .max (levelAgain a) (levelAgain b)
  | .imax a b => .imax (levelAgain a) (levelAgain b)
  | .param n => .param (nameAgain n)
  | .mvar n => .mvar ⟨nameAgain n.name⟩
def exprAgain : Expr → Expr
  | .bvar i => .bvar i
  | .fvar n => .fvar ⟨nameAgain n.name⟩
  | .mvar n => .mvar ⟨nameAgain n.name⟩
  | .sort l => .sort (levelAgain l)
  | .const n ls => .const (nameAgain n) (ls.map levelAgain)
  | .app f a => .app (exprAgain f) (exprAgain a)
  | .lam n t b i => .lam (nameAgain n) (exprAgain t) (exprAgain b) i
  | .forallE n t b i => .forallE (nameAgain n) (exprAgain t) (exprAgain b) i
  | .letE n t v b nondep => .letE (nameAgain n) (exprAgain t) (exprAgain v) (exprAgain b) nondep
  | .lit l => .lit l
  | .mdata m b => .mdata m (exprAgain b)
  | .proj n i b => .proj (nameAgain n) i (exprAgain b)

private def check (name : String) (right : Bool) : IO Unit := unless right do throw (.userError s!"{name} went wrong")

def checkExpr (what : String) (e : Expr) : IO Unit := do
  check what (isHave' e == isHave e && hasFVar' e == e.hasFVar && bothData' e == bothData e)
  check s!"the numbers in {what}" (bothData' e == bothData (exprAgain e))

/-- These are in the program's file. Lean's compiler worked out the hash of each one when it wrote the program. -/
def fixedNames : List Name := [`Nat, `Nat.succ, `a.b.c, `List.nil, .anonymous, .num `x 7, `«a b».«∀»]
def fixedExpr : Expr := .app (.const `Nat.succ []) (.app (.const `Nat.succ []) (.const `Nat.zero []))

def main : IO Unit := do
  for n in fixedNames do check s!"the name {n}" (hashOf' n == n.hash && hashOf' n == hashOf' (nameAgain n))
  checkExpr "an expression from the program's file" fixedExpr
  for i in [0:1000] do
    let n ← someName true 4
    check "a name" (hashOf' n == n.hash)
    let l ← someLevel 5
    check "a level" (ups' l 3 == ups l 3)
    let e ← someExpr true (i % 6)
    let a ← someExpr true (i % 4)
    checkExpr "an expression" e
    -- Lean's C++ code makes all of these.
    let x : Expr := .fvar ⟨`x⟩
    checkExpr "an expression with something filled in" (e.instantiate1 a)
    checkExpr "an expression with something taken out" ((Expr.app e x).abstract #[x])
    checkExpr "an expression with other levels" ((Expr.app e (.sort (.succ (.param `u)))).instantiateLevelParams [`u, `x] [l, .zero])
    checkExpr "an expression with its variables moved" (e.liftLooseBVars 0 3)
    checkExpr "a function that's called" ((Expr.lam `x e (.app (.bvar 0) e) .default).beta #[a])
  IO.println "Name, Level, Expr: right for 1000 of each that Lean made, for 5000 expressions from Lean's C++ code, and for some from the program's file. Each number in them is the one that Lean's own function gives"

end Tests.Exprs
