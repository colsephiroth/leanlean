import Tests.Exprs
import LeanLean.Compiler.LeansC

/-! New names, levels and expressions, as Lean itself makes them. With each one goes a number that has a hash in it, how many variables are open, how deep it is, and a few answers. Lean works out the hash in C, and the claims here name
each bit of that C that they trust. `X86/NewExprs.lean` and `Arm/NewExprs.lean` compile the functions here, and some from Lean itself just as they are.

`Exprs.lean` has functions that only look, and the values to try them on. -/

namespace Tests.Exprs
open Lean

/-- Lean's own `mkLet` can also say that it's a `have`. This one never does. -/
def plainLet (x : Name) (t v b : Expr) : Expr := .letE x t v b false
/-- The new one has the same expression in it twice, and Lean keeps only one of it in memory. -/
def onItself (e : Expr) : Expr := .app e e
/-- It takes an expression apart, and makes one just like it. So all the numbers in there are new ones. -/
def withMark (e : Expr) : Expr := match e with
  | .app f a => .app (withMark f) a
  | e => .mdata {} e
/-- Whether there's a free variable in it is an answer that somebody hands over here. -/
def saysOpen (e : Expr) (yes : Bool) : List UInt64 := [Expr.mkData e.hash.toUInt32Wrapping 0 1 yes]
/-- The number of a level is there to ask for. `Level.zero` has no cell, so for that one it gets worked out here. -/
def levelNumber (l : @& Level) : UInt64 := l.data

/-! A type of your own can have such a number too. Lean's compiler can look into this one, so it needs no C. -/

def oneDeeper (h : Values.Hashed) : Values.Hashed := .one true h
/-- Nobody makes the new value here, because all that's asked of it is the number. -/
def nodesOfNew (h : Values.Hashed) : List UInt64 := [(Values.Hashed.one true h).nodes, h.nodes]

/-! ## Values to try them on -/

def sayHashed : Values.Hashed → String
  | .leaf => sayPlain 0 []
  | h@(.one deep sub) => sayCell 1 [sayHashed sub] h.nodes [deep.toNat]
def newHashedLine (deep : List Bool) : String :=
  let h := deep.foldr Values.Hashed.one .leaf
  s!"try;{sayHashed h};;\{{right [("Exprs.oneDeeper", "same", sayHashed (oneDeeper h)), ("Exprs.nodesOfNew", "same", sayList sayWord (nodesOfNew h))]}}"

/-- How many parts a name has. A function that goes through all of them needs more stack for more parts. -/
def partsOf : Name → Nat | .anonymous => 0 | .str p _ | .num p _ => partsOf p + 1

def newNameLines (big : Bool) (n : Name) : IO (List String) := do
  let s ← pick "" ["x", "succ", "é∀", "_@.a.long.name.that.takes.more.than.one.word", "1234567", "12345678"]
  let i ← pick 0 [1, 7, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70 + 5]
  let (p, q) := (← someName big 2, ← someName big 3)
  let l ← (List.range (← IO.rand 0 3)).mapM fun _ => someLevel 2
  let (t, v, b) := (← someExpr big 2, ← someExpr big 1, ← someExpr big 3)
  let info ← someInfo
  let isHave ← pick true [false]
  let i' ← IO.rand 0 5
  return [s!"try;{sayName n};;\{{right [("Lean.Name.mkStr", "same", s!"{sayName (.str n s)},{sayText s}"), ("Lean.Name.mkNum", "same", s!"{sayName (.num n i)},{sayNat i}"),
    ("Lean.Name.replacePrefix", "same", s!"{sayName (n.replacePrefix p q)},{sayName p},{sayName q}"), ("Lean.mkLevelParam", "same", sayLevel (mkLevelParam n)), ("Lean.mkLevelMVar", "same", sayLevel (mkLevelMVar ⟨n⟩)),
    ("Lean.mkFVar", "same", sayExpr (mkFVar ⟨n⟩)), ("Lean.mkMVar", "same", sayExpr (mkMVar ⟨n⟩)), ("Lean.mkConst", "same", s!"{sayExpr (mkConst n l)},{sayList sayLevel l}"),
    ("Lean.mkLambda", "same", s!"{sayExpr (mkLambda n info t b)},{sayInfo info},{sayExpr t},{sayExpr b}"), ("Lean.mkForall", "same", s!"{sayExpr (mkForall n info t b)},{sayInfo info},{sayExpr t},{sayExpr b}"),
    ("Lean.mkProj", "same", s!"{sayExpr (mkProj n i' b)},{sayNat i'},{sayExpr b}"), ("Exprs.plainLet", "same", s!"{sayExpr (plainLet n t v b)},{sayExpr t},{sayExpr v},{sayExpr b}"),
    ("Lean.mkLet", "same", s!"{sayExpr (mkLet n t v b isHave)},{sayExpr t},{sayExpr v},{sayExpr b},{isHave.toNat}"), ("high", "", toString (partsOf n))]}}"]
def newLevelLine (l m : Level) (k : Nat) : String :=
  s!"try;{sayLevel l};;\{{right [("Lean.mkLevelSucc", "same", sayLevel (mkLevelSucc l)), ("Lean.mkLevelMax", "same", s!"{sayLevel (mkLevelMax l m)},{sayLevel m}"), ("Lean.mkLevelIMax", "same", s!"{sayLevel (mkLevelIMax l m)},{sayLevel m}"),
    ("Lean.Level.addOffset", "same", s!"{sayLevel (l.addOffset k)},{sayNat k}"), ("Lean.mkSort", "same", sayExpr (mkSort l)), ("Exprs.levelNumber", "register", toString (levelNumber l))]}}"
def newExprLine (e a : Expr) : String :=
  s!"try;{sayExpr e};;\{{right [("Lean.mkApp", "same", s!"{sayExpr (mkApp e a)},{sayExpr a}"), ("Exprs.onItself", "same", sayExpr (onItself e)), ("Exprs.withMark", "same", sayExpr (withMark e)),
    ("Exprs.saysOpen", "same", s!"{sayList sayWord (saysOpen e e.hasLevelParam)},{e.hasLevelParam.toNat}"), ("high", "", toString (tall e))]}}"
/-- Lean keeps how many variables are open in 20 bits. With more than that, Lean's own code stops the whole program, and the code here gives up, the same as when there's no room. -/
def newNatLine (n : Nat) : String :=
  let var := if n < 2 ^ 20 - 1 then ("same", sayExpr (mkBVar n)) else ("limit", "0")
  s!"try;{sayNat n};;\{{right [("Lean.mkRawNatLit", "same", sayExpr (mkRawNatLit n)), ("Lean.mkBVar", var)]}}"
def newTextLine (s : String) : String := s!"try;{sayText s};;\{{right [("Lean.mkStrLit", "same", sayExpr (mkStrLit s))]}}"

def newLines : IO (List String) := do
  let names ← (List.range 150).flatMapM fun i => do let big := i % 4 = 0; newNameLines big (← someName big 4)
  let levels ← (List.range 150).mapM fun _ => return newLevelLine (← someLevel 4) (← someLevel 3) (← IO.rand 0 5)
  let exprs ← (List.range 150).mapM fun i => do let big := i % 4 = 0; return newExprLine (← someExpr big (i % 6)) (← someExpr big 2)
  let nats ← (List.range 150).mapM fun _ => return newNatLine (← pick 0 [1, 2 ^ 20 - 3, 2 ^ 20 - 2, 2 ^ 20 - 1, 2 ^ 20, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 200 + 3, ← IO.rand 0 1000])
  let texts ← (List.range 150).mapM fun _ => do
    return newTextLine (String.ofList (← (List.range (← IO.rand 0 20)).mapM fun _ => pick 'a' ['Z', '0', ' ', 'é', '∀', '😀']))
  let hashed ← (List.range 150).mapM fun _ => return newHashedLine (← (List.range (← IO.rand 0 6)).mapM fun _ => pick true [false])
  return names ++ levels ++ exprs ++ nats ++ texts ++ hashed

end Tests.Exprs
