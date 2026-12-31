import LeanLean.Lint.Named
import Tests.Exprs
import Lean.Meta.Basic

/-! Functions that do a step of one kind inside of another: an `IO` step in `CoreM` or `MetaM`, or in an `EIO` with errors of its own. Then an error of the first kind has to become one of the second kind.
`Tests/X86/Inside.lean` and `Tests/Arm/Inside.lean` compile them. -/

namespace Tests.Refs
open Lean

/-- The first number goes, and if there's none, that's an error. -/
@[noinline] def takeOut (r : IO.Ref (List Nat)) : IO Nat := do
  match ← r.get with
  | [] => throw (.userError "empty")
  | x :: xs => r.set xs; return x

/-- Errors of our own. -/
inductive Oops where
  | zero (after : Nat)
  | outside (e : IO.Error)

/-- Two `IO` steps where errors are something else. -/
def takeTwo (r : IO.Ref (List Nat)) : EIO Oops Nat := do
  let x ← (takeOut r).toEIO .outside
  let y ← (takeOut r).toEIO .outside
  if y == 0 then throw (.zero x)
  return x + y

/-- The error becomes a value, and nothing can go wrong any more. -/
def asValue (r : IO.Ref (List Nat)) : BaseIO (Except IO.Error Nat) := (takeOut r).toBaseIO
/-- Something else to do if there's an error. -/
def orStart (r : IO.Ref (List Nat)) : BaseIO (List Nat) := (List.replicate 2 <$> takeOut r).catchExceptions fun _ => do
  r.set [7]
  return []
/-- `finally` happens in any case, also after an error. -/
def always (r s : IO.Ref (List Nat)) : IO Nat := do
  try takeOut r finally s.modify (1 :: ·)

/-- **An `IO` step in `CoreM`.** Lean turns an `IO` error into one of its own here, but reading a reference never gives one. -/
def ask (r : IO.Ref Nat) : CoreM Nat := r.get
/-- This step can stop with an error, and then `CoreM` stops with a message of ours. The message has the place in the file that Lean is at. -/
def takeInCore (r : IO.Ref (List Nat)) : CoreM Nat := do
  let ref := (← read).ref
  (takeOut r).toEIO fun _ => Exception.error ref (.ofFormatWithInfos ⟨.text "there's nothing left", {}⟩)
/-- A state of its own on top of `CoreM`. -/
def tick (xs : List Nat) : StateRefT Nat CoreM (List Nat) := do
  modify (· + 1)
  return (← get) :: xs

/-- `MetaM` keeps its state in a reference, so this is an `IO` step too. -/
def waiting : MetaM (PersistentArray Meta.PostponedEntry) := return (← get).postponed
/-- And so is every change. -/
def noMarks (xs : List Nat) : MetaM (List Nat) := do
  modify fun s => { s with zetaDeltaFVarIds := {} }
  return 0 :: xs

/-! ## One line for all other cases -/

inductive Thing where
  | none
  | one (n : Nat)
  | many (xs : List Nat)
  | other

/-- Only one constructor has a line of its own. -/
def whatIsIn (r : IO.Ref Thing) (ys : List Nat) : BaseIO (List Nat) := do
  match ← r.get with
  | .many xs => return xs
  | _ => r.set .other; return ys

/-- With a number in there, and two things to look at. -/
def fiveOrLess (r : IO.Ref Thing) (ys : List Nat) : BaseIO (List Nat) := do
  match ← r.get, ys with
  | .one 5, [] => r.set .none; return [5]
  | .many xs, _ => return xs
  | _, ys => return ys

/-- `Marks` is only another name for a list. -/
def Marks := List Nat
def swapMarks (r : IO.Ref (Nat × Marks)) (new : Marks) : BaseIO Marks := do
  let (n, old) ← r.get
  r.set (n + 1, new)
  return old

/-! ## What Lean's own code does

The scripts have their own idea of what each of these functions does. Here Lean's own compiler says it: for each call what goes in, the answer, and then what's in the references. -/

private def few : IO (List Nat) := do (List.range (← IO.rand 0 4)).mapM fun _ => do if (← IO.rand 0 2) = 0 then return 0 else IO.rand 0 (10 ^ 20)
private def thing : IO Thing := do
  match ← IO.rand 0 4 with
  | 0 => return .none
  | 1 => return .one 5
  | 2 => return .one (← IO.rand 0 9)
  | 3 => return .many (← few)
  | _ => return .other
private def sayThing : Thing → String
  | .none => "[0]"
  | .one n => s!"[1,{n}]"
  | .many xs => s!"[2,{xs}]"
  | .other => "[3]"
private def sayIO (e : IO.Error) : String := (Json.str (toString e)).compress
/-- The answer, or the error. -/
private def answer {ε α : Type} (error : ε → String) (good : α → String) (x : EIO ε α) : BaseIO String := return match ← x.toBaseIO with | .ok a => good a | .error e => s!"[\"error\",{error e}]"
private def inCore {α : Type} (x : CoreM α) : EIO Exception α := do
  Prod.fst <$> x.run { fileName := "", fileMap := default } { env := ← (mkEmptyEnvironment.toEIO fun e => .error .missing (toString e)) }

/-- The calls. All the numbers in them are random. -/
def lines : IO (List String) := (·.flatten) <$> (List.range 40).mapM fun _ => do
  let (xs, ys, n, t) := (← few, ← few, ← IO.rand 0 (10 ^ 20), ← thing)
  let list (name : String) (f : IO.Ref (List Nat) → BaseIO String) : IO String := do
    let r ← IO.mkRef xs
    return s!"inside;{name};[{xs}];[{← f r},{← r.get}]"
  let (r, s, k, u, v, w) := (← IO.mkRef xs, ← IO.mkRef ys, ← IO.mkRef n, ← IO.mkRef t, ← IO.mkRef t, ← IO.mkRef (n, xs))
  return [
    ← list "takeOut" fun r => answer sayIO toString (takeOut r),
    ← list "takeTwo" fun r => answer (fun | .zero n => toString n | .outside e => sayIO e) toString (takeTwo r),
    ← list "asValue" fun r => do return match ← asValue r with | .ok n => toString n | .error e => s!"[\"error\",{sayIO e}]",
    ← list "orStart" fun r => toString <$> orStart r,
    s!"inside;always;[{xs},{ys}];[{← answer sayIO toString (always r s)},{← r.get},{← s.get}]",
    s!"inside;ask;[{n}];[{← answer (fun _ => "0") toString (inCore (ask k))},{← k.get}]",
    ← list "takeInCore" fun r => do
      match ← (inCore (takeInCore r)).toBaseIO with
      | .ok n => return toString n
      | .error e => return s!"[\"error\",{(Json.str (← e.toMessageData.toString)).compress}]",
    s!"inside;tick;[{xs},{n}];[{← answer (fun _ => "0") toString (inCore (tick xs k))},{← k.get}]",
    s!"inside;noMarks;[{xs}];[{← answer (fun _ => "0") toString (inCore (noMarks xs).run')}]",
    s!"inside;whatIsIn;[{sayThing t},{ys}];[{← whatIsIn u ys},{sayThing (← u.get)}]",
    s!"inside;fiveOrLess;[{sayThing t},{ys}];[{← fiveOrLess v ys},{sayThing (← v.get)}]",
    s!"inside;swapMarks;[[{n},{xs}],{ys}];[{show List Nat from ← swapMarks w ys},[{(← w.get).1},{show List Nat from (← w.get).2}]]"]

end Tests.Refs
