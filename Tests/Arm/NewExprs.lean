import Tests.NewExprs
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm
import LeanLean.Programs.Pool.IntsArm
import LeanLean.Programs.Pool.WholeArm

/-! The functions from `Tests/NewExprs.lean`, as Arm machine code, and some from Lean itself. Nothing about those was changed. Behind `trusting` is the C that the claim takes at its word. -/

open LeanLean

namespace Tests.Exprs
compile_def plainLet for arm trusting mixHash32 exprData
compile_def onItself for arm trusting Lean.Expr.mkAppData
compile_def withMark for arm trusting mixHash32 exprData Lean.Expr.mkAppData
compile_def levelNumber for arm trusting levelData
compile_def saysOpen for arm trusting exprData
compile_def oneDeeper for arm
compile_def nodesOfNew for arm
end Tests.Exprs

compile_def Lean.Name.mkStr for arm trusting mixHash textHash
compile_def Lean.Name.mkNum for arm trusting mixHash
compile_def Lean.Name.replacePrefix for arm trusting mixHash textHash
compile_def Lean.mkLevelSucc for arm trusting mixHash levelData
compile_def Lean.mkLevelMax for arm trusting mixHash levelData
compile_def Lean.mkLevelIMax for arm trusting mixHash levelData
compile_def Lean.mkLevelParam for arm trusting mixHash levelData
compile_def Lean.mkLevelMVar for arm trusting mixHash levelData
compile_def Lean.Level.addOffset for arm trusting mixHash levelData
compile_def Lean.mkBVar for arm trusting mixHash exprData
compile_def Lean.mkFVar for arm trusting mixHash exprData
compile_def Lean.mkMVar for arm trusting mixHash exprData
compile_def Lean.mkSort for arm trusting mixHash exprData levelData
compile_def Lean.mkConst for arm trusting mixHash exprData levelData
compile_def Lean.mkApp for arm trusting Lean.Expr.mkAppData
compile_def Lean.mkLambda for arm trusting mixHash32 exprData
compile_def Lean.mkForall for arm trusting mixHash32 exprData
compile_def Lean.mkLet for arm trusting mixHash32 exprData
compile_def Lean.mkRawNatLit for arm trusting mixHash numberHash exprData
compile_def Lean.mkStrLit for arm trusting mixHash textHash exprData
compile_def Lean.mkProj for arm trusting mixHash mixHash32 exprData
