import Tests.NewExprs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Code
import LeanLean.Programs.Pool.Ints
import LeanLean.Programs.Pool.Whole

/-! The functions from `Tests/NewExprs.lean`, as x86-64 machine code, and some from Lean itself. Nothing about those was changed. Behind `trusting` is the C that the claim takes at its word. -/

open LeanLean

namespace Tests.Exprs
compile_def plainLet trusting mixHash32 exprData
compile_def onItself trusting Lean.Expr.mkAppData
compile_def withMark trusting mixHash32 exprData Lean.Expr.mkAppData
compile_def levelNumber trusting levelData
compile_def saysOpen trusting exprData
compile_def oneDeeper
compile_def nodesOfNew
end Tests.Exprs

compile_def Lean.Name.mkStr trusting mixHash textHash
compile_def Lean.Name.mkNum trusting mixHash
compile_def Lean.Name.replacePrefix trusting mixHash textHash
compile_def Lean.mkLevelSucc trusting mixHash levelData
compile_def Lean.mkLevelMax trusting mixHash levelData
compile_def Lean.mkLevelIMax trusting mixHash levelData
compile_def Lean.mkLevelParam trusting mixHash levelData
compile_def Lean.mkLevelMVar trusting mixHash levelData
compile_def Lean.Level.addOffset trusting mixHash levelData
compile_def Lean.mkBVar trusting mixHash exprData
compile_def Lean.mkFVar trusting mixHash exprData
compile_def Lean.mkMVar trusting mixHash exprData
compile_def Lean.mkSort trusting mixHash exprData levelData
compile_def Lean.mkConst trusting mixHash exprData levelData
compile_def Lean.mkApp trusting Lean.Expr.mkAppData
compile_def Lean.mkLambda trusting mixHash32 exprData
compile_def Lean.mkForall trusting mixHash32 exprData
compile_def Lean.mkLet trusting mixHash32 exprData
compile_def Lean.mkRawNatLit trusting mixHash numberHash exprData
compile_def Lean.mkStrLit trusting mixHash textHash exprData
compile_def Lean.mkProj trusting mixHash mixHash32 exprData

namespace Tests.Exprs
open LeanLean.Compile LeanLean.X86 Lean

/-- **Math:** (∀f, a: mkAppData.code comes back from (f, a) with mkAppData(f, a)) ⇒ mkApp.code makes f a, or says that there's no room, on any real chip

**English:** if this bit of Lean's own C does what it should, then the machine code makes the same expression as Lean's own `mkApp`, with the same number in it. -/
theorem mkApp_compiled (real : RealChip)
    (trust_mkAppData : ∀ f a, Returns (linuxOn real) Expr.mkAppData.code (f, a) (Expr.mkAppData f a))
    (f a : Expr) (desk f_word a_word : Word) (others : List Holder) (P : Pool)
    (fine : Fine leanCounts desk P.bytes.out (.value f_word (made f) :: .value a_word (made a) :: others)) :
    Makes (linuxOn real) mkApp.code leanCounts desk (desk, f_word, a_word, P) (mkApp f a) others P (mkApp.room f a) 192 :=
  mkApp.compiled real trust_mkAppData f a desk f_word a_word others P fine

end Tests.Exprs
