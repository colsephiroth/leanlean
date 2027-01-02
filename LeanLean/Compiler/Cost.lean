import LeanLean.Compiler.C
import LeanLean.Compiler.Functions
import LeanLean.Runtime.Core.RowRoom

/-! # Layer 5: what a compiled function costs

How many bytes of code there are, how much of the stack it uses, and how much new memory it can need. Nobody writes these down by hand: `compile_def f` makes two more things next to the claim.

- `f.cost`: the numbers, as an ordinary Lean definition. They can depend on the arguments, so it takes the same ones as `f`.
- `f.cost_holds`: the proof that these numbers are right. It's the claim again, with the numbers from `f.cost` in it.

So the numbers can't go out of date, and a proof can use them. Something that picks the cheaper one of two functions could look them up here.

They stay separate and never become one score, because what matters depends on what the code is for: small, quick, or careful with memory. How many instructions run, and how often they read and write
memory, would be more fields in `Cost`, once a claim says it. Everything in there is proved. An estimate, like one for the speed, belongs somewhere else, under a name that says that it's an estimate.

People see the numbers when they hover over `f.code`, `f.compiled`, or the `f` in the command itself, and `#cost f` says them too. That command is in `Trusts.lean`, because it says "proved" only if `#trusts` does. -/

namespace LeanLean

/-- What a compiled function costs.

**Math:** cost(f, x) = (bytes, stack, room), with room ∈ ℕ ∪ {none}

**English:** all of it is with everything that the function calls.

- `bytes`: how many bytes of code there are.
- `stack`: how much of the stack it needs at most, in boxes.
- `room`: how much new memory it needs at most, in boxes. `none` means that the claim doesn't say. -/
structure Cost where
  bytes : Nat
  stack : Nat
  room  : Option Nat

/-- Does this list have `n` things in it? It counts down one by one, so that Lean's proof checker can do it for very long code too. -/
def hasLength : List Byte → Nat → Bool
  | [], 0 => true
  | _ :: l, n + 1 => hasLength l n
  | _, _ => false
theorem hasLength_eq : ∀ {l : List Byte} {n : Nat}, hasLength l n = true → l.length = n
  | [], 0, _ => rfl
  | _ :: _, _ + 1, h => congrArg Nat.succ (hasLength_eq h)

/-- What's true for the number in the claim is true for the number in `Cost`. -/
theorem Cost.of_room {P : Nat → Prop} {r : Nat} (h : P r) : ∀ n, some r = some n → P n := fun _ e => Option.some.inj e ▸ h

namespace Compile.Costs
open Lean Meta Elab Elab.Command Compile.Command

-- No claim is built from anything in here. The proofs that come out are checked by Lean like any other.
set_option linter.panic false

/-- How many bytes there are in some code. Long code is in pieces, and the code of a function that makes values is that of another one. -/
partial def countBytes (env : Environment) (e : Expr) (n : Nat := 0) : Option Nat :=
  match e with
  | .mdata _ e => countBytes env e n
  | .const c _ => do countBytes env (← (← env.find? c).value?) n
  | _ =>
    if e.isAppOfArity ``List.nil 1 then some n
    else if e.isAppOfArity ``List.cons 3 then countBytes env e.appArg! (n + 1)
    else if e.isAppOfArity ``HAppend.hAppend 6 then do countBytes env e.appArg! (← countBytes env e.appFn!.appArg! n)
    else none

/-- How many bytes that is, and the proof. If there's a theorem already, `code.size`, that's the one. -/
partial def sizeOf (code : Name) : MetaM (Nat × Expr) := do
  -- The code of a function that makes values is that of another one, so what's known about that one holds here too.
  if let some (.const c _) := ((← getEnv).find? code).bind (·.value?) then return ← sizeOf c
  if let some info := (← getEnv).find? (code ++ `size) then
    if let some (_, _, n) := info.type.eq? then if let some n := n.nat? <|> n.rawNatLit? then return (n, mkConst (code ++ `size))
  let some n := countBytes (← getEnv) (mkConst code) | throwError "I can't count the bytes of '{code}'."
  return (n, mkApp3 (mkConst ``hasLength_eq) (mkConst code) (mkNatLit n) (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``true)))

/-- The variables that these mention, in the order of `xs`, with those that their types mention. -/
partial def variablesOf (xs : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut todo := es
  let mut used : FVarIdSet := {}
  while !todo.isEmpty do
    let e ← instantiateMVars todo.back!
    todo := todo.pop
    for x in (collectFVars {} e).fvarIds do
      unless used.contains x do
        used := used.insert x
        todo := todo.push (← inferType (.fvar x))
  return xs.filter (used.contains ·.fvarId!)

/-- What `f.cost` is and what `f.cost_holds` says, both worked out from `f.code` and `f.compiled`, and the proof. -/
def costFrom (c : Computer) (f : Name) (version : Name := .anonymous) : MetaM (Declaration × Declaration) := do
  let of (part : Name) := f ++ version ++ c.names ++ part
  let (code, compiled) := (mkConst (of `code), of `compiled)
  let (bytes, counted) ← sizeOf (of `code)
  forallTelescope (← getConstInfo compiled).type fun xs said => do
    let args := said.getAppArgs
    let last := args.size - 1
    let stack := args[last]!
    let isMaking := said.isAppOf ``Makes || said.isAppOf ``MakesNew || said.isAppOf ``MakesAnywhere || said.isAppOf `LeanLean.MakesOn || said.isAppOf ``MakesOnAnywhere
    unless args.contains code && (isMaking || said.isAppOf ``Returns || said.isAppOf ``Comes || said.isAppOf ``Runs) do throwError "I didn't expect this claim:{indentExpr said}"
    let nat := mkConst ``Nat
    let some_ (n : Expr) := mkApp2 (mkConst ``Option.some [0]) nat n
    let room ← if isMaking then pure (some_ args[last - 1]!) else do
      -- `Returns` says that the answer has only memory that came with the argument. That's no new memory, unless the argument is where new memory comes from.
      let isSource (e : Expr) := e.isConstOf ``Pool || e.isConstOf ``Heap || e.isConstOf ``Heap.Raw
      let unsaid := said.isAppOf ``Runs || ((← instantiateMVars (← inferType args[7]!)).find? isSource).isSome
      pure <| if unsaid then mkApp (mkConst ``Option.none [0]) nat else some_ (mkNatLit 0)
    -- The same arguments as `f`.
    let its := ((args.find? (·.getAppFn.isConstOf f)).map (·.getAppArgs)).getD #[]
    let ys ← variablesOf xs (its.push stack |>.push room)
    let numbers := .defnDecl { name := of `cost, levelParams := [], type := ← mkForallFVars ys (mkConst ``Cost), value := ← mkLambdaFVars ys (mkApp3 (mkConst ``Cost.mk) (mkNatLit bytes) stack room)
                               hints := .abbrev, safety := .safe }
    let cost := mkAppN (mkConst (of `cost)) ys
    let field (n : Name) := mkApp (mkConst n) cost
    let proof := mkAppN (mkConst compiled) xs
    let (claim, proof) ← if !isMaking then pure (mkAppN said.getAppFn (args.set! last (field ``Cost.stack)), proof) else
      withLocalDeclD `n nat fun n => do
        let P := mkAppN said.getAppFn ((args.set! last (field ``Cost.stack)).set! (last - 1) n)
        let h ← mkEq (field ``Cost.room) (some_ n)
        pure (← mkForallFVars #[n] (← mkArrow h P), mkApp3 (mkConst ``Cost.of_room) (← mkLambdaFVars #[n] P) args[last - 1]! proof)
    let length := mkApp3 (mkConst ``Eq [1]) nat (mkApp2 (mkConst ``List.length [0]) (mkConst ``Byte) code) (field ``Cost.bytes)
    return (numbers, .thmDecl { name := of `cost_holds, levelParams := [], type := ← mkForallFVars xs (mkAnd length claim), value := ← mkLambdaFVars xs (mkApp4 (mkConst ``And.intro) length claim counted proof) })

/-- Make `f.cost` and `f.cost_holds`. -/
def addCost (c : Computer) (f : Name) (version : Name := .anonymous) : MetaM Unit := do
  let (numbers, holds) ← costFrom c f version
  addDecl numbers
  setReducibleAttribute (f ++ version ++ c.names ++ `cost)
  withOptions (Elab.async.set · false) <| addDecl holds

/-- Is `f.cost` what comes out of the claim? Anybody can write down a definition with that name. So nobody may say that its numbers are proved before looking at the claim itself. -/
def costHolds (c : Computer) (f : Name) : MetaM Bool := do
  let env ← getEnv
  let of (part : Name) := f ++ c.names ++ part
  unless [`code, `compiled, `cost, `cost_holds].all (env.contains <| of ·) do return false
  let (.defnDecl numbers, .thmDecl holds) ← costFrom c f | return false
  let (some (.defnInfo n), some (.thmInfo h), some (.thmInfo _)) := (env.find? (of `cost), env.find? (of `cost_holds), env.find? (of `compiled)) | return false
  return n.value == numbers.value && h.type == holds.type

/-! ## Saying it -/

/-- What `f.cost` says, for people: numbers, or formulas if it depends on the arguments. -/
structure Said where
  bytes : String
  stack : String
  /-- `none` if the claim doesn't say. -/
  room  : Option String
  /-- If the room is a function that calls itself, how much it is each time. -/
  turns : String := ""

/-- A number the way people write it. -/
def written (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  if let some n := e.nat? <|> e.rawNatLit? then return toString n
  let said ← withOptions (·.setBool `pp.proofs false) <| ppExpr e
  return " ".intercalate ((said.pretty 100000).split Char.isWhitespace |>.toStringList.filter (· ≠ ""))

/-- What one way through a function comes to: so many boxes, so many blocks for an array, so many for a string, and so many for a number that's too big for a word. How big such a block has to be depends on what's in it. -/
structure Sum where
  boxes  : Nat := 0
  blocks : Nat := 0
  texts  : Nat := 0
  numbers : Nat := 0
  deriving BEq, Inhabited
def Sum.most (a b : Sum) : Sum := ⟨max a.boxes b.boxes, max a.blocks b.blocks, max a.texts b.texts, max a.numbers b.numbers⟩
def Sum.add (a b : Sum) : Sum := ⟨a.boxes + b.boxes, a.blocks + b.blocks, a.texts + b.texts, a.numbers + b.numbers⟩
def Sum.words (s : Sum) : String :=
  let blocks (n : Nat) (one many : String) : List String := if n == 0 then [] else [if n == 1 then s!"a block for {one}" else s!"{n} blocks for {many}"]
  match (if s.boxes == 0 then [] else [toString s.boxes]) ++ blocks s.blocks "an array" "arrays" ++ blocks s.texts "a string" "strings" ++ blocks s.numbers "a number, if it's too big for a word" "numbers that are too big for a word" with
  | [] => "0"
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | l => ", ".intercalate (l.take (l.length - 1)) ++ s!" and {l.getLast!}"

/-- What one time through a function adds up to, at most: `ends` if it's done then, and `again` if it calls itself. The compiler writes `f.room` for a function that makes values, and this looks into it.
Those that call themselves are in `loops`, and the others are counted right where they're used. -/
structure Turn where
  ends  : Sum := {}
  again : Option Sum := none

/-- What's found on the way: the functions that call themselves, and what I can't count. -/
structure Found where
  loops : Array (Name × Turn) := #[]
  other : Array String := #[]
  /-- Does it call functions that somebody handed over? -/
  handed : Bool := false
  /-- Is there a way with a number that doesn't fit in a word? Then the function always gives the error there, and its room is more than there is. -/
  never : Bool := false

partial def turnOf (room : Name) : StateRefT Found MetaM Turn := do
  let some value := (← getConstInfo room).value? | return {}
  let ways ← lambdaTelescope value fun xs body => do
    -- With functions that call each other, a call to any of them goes around once more. What each of them does is in an equation.
    if !(mates (← getEnv) room).isEmpty then
      let some (_, _, says) := (← inferType (mkAppN (mkConst (room ++ `does)) xs)).eq? | return []
      through none says
    else if body.getAppFn.isConstOf ``bySize then
      -- `bySize size (fun x again => …) x`
      lambdaTelescope (body.getArg! 3) fun ys body => do through (some ys[1]!) body
    else through none body
  return { ends := (most (ways.filter (!·.2))).getD {}, again := most (ways.filter (·.2)) }
where
  mates (env : Environment) (room : Name) : Array Name := ((families.getState env).find? room).getD #[]
  most (l : List (Sum × Bool)) : Option Sum := match l with
    | [] => none
    | (s, _) :: l => some (l.foldl (·.most ·.1) s)
  /-- The most for each of the two kinds of way is enough. -/
  few (l : List (Sum × Bool)) : List (Sum × Bool) := [false, true].filterMap fun b => (most (l.filter (·.2 == b))).map (·, b)
  /-- Each way through, and whether it goes around once more. -/
  through (self : Option Expr) (e : Expr) : StateRefT Found MetaM (List (Sum × Bool)) := do
    let e := e.consumeMData
    let unknown : StateRefT Found MetaM (List (Sum × Bool)) := do
      let said ← written e
      modify fun s => if s.other.contains said then s else { s with other := s.other.push said }
      return [({}, false)]
    if let some n := e.nat? <|> e.rawNatLit? then
      if n < tooMuch then return [({ boxes := n }, false)]
      modify ({ · with never := true })
      return []
    match e.getAppFn, e.getAppArgs with
    | .lam .., #[] => lambdaTelescope e fun _ b => through self b
    | .const ``HAdd.hAdd _, #[_, _, _, _, a, b] => do
      let (as, bs) := (← through self a, ← through self b)
      return few (as.flatMap fun (n, x) => bs.map fun (m, y) => (n.add m, x || y))
    | .const ``rowNeed _, #[a, k] =>
      -- With the length known, it's a number.
      if let (some a, some k) := (a.nat? <|> a.rawNatLit?, k.nat? <|> k.rawNatLit?) then return [({ boxes := rowNeed a k }, false)]
      return [({ blocks := 1 }, false)]
    | .const ``textNeed _, _ => return [({ texts := 1 }, false)]
    -- Is there enough of the stack left for a function that somebody handed over?
    | .const ``dite _, #[_, .app (.app (.app (.app (.const ``LE.le _) _) _) (.app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal 1280))) _)) _, _, a, _] => through self a
    | .const ``numberNeed _, #[limit, _, _, n, _] =>
      -- A small one needs nothing.
      if let (some limit, some n) := (limit.nat? <|> limit.rawNatLit?, n.nat? <|> n.rawNatLit?) then if n < limit then return [({}, false)]
      return [({ numbers := 1 }, false)]
    | .const ``intNeed _, _ => return [({ numbers := 1 }, false)]
    | .const ``dite _, #[_, _, _, a, b] | .const ``ite _, #[_, _, _, a, b] => return few ((← through self a) ++ (← through self b))
    | f@(.fvar _), _ => if self == some f then return [({}, true)] else unknown
    | .const c _, args =>
      if let .str t "casesOn" := c then if let some (.inductInfo i) := (← getEnv).find? t then
        let first := i.numParams + 1 + i.numIndices + 1
        return few (← args[first:first + i.ctors.length].toArray.toList.flatMapM (through self))
      -- The rest, after a step with references. How much that is can depend on what's in them.
      if c == `LeanLean.Course.room then return ← lambdaTelescope args[2]! fun _ b => through self b
      -- A function that somebody handed over.
      if c == ``Lib.room || c == ``Lib.roomOn then
        modify ({ · with handed := true })
        return [({}, false)]
      unless c matches .str _ "room" do return ← unknown
      let around := (mates (← getEnv) room).contains c
      if (← get).loops.any (·.1 == c) then return [({}, around)]
      -- It gets its place now, so that they stay in the order in which they run.
      modify fun s => { s with loops := s.loops.push (c, {}) }
      let t ← turnOf c
      if t.again.isNone && !around then
        modify fun s => { s with loops := s.loops.filter (·.1 != c) }
        return [(t.ends, false)]
      modify fun s => { s with loops := s.loops.map fun l => if l.1 == c then (c, t) else l }
      return [({}, around)]
    | _, _ => unknown

/-- Say how much room `f` needs, `f.room xs` for example. -/
def sayRoom (e : Expr) : MetaM (String × String) := do
  let .const room _ := e.getAppFn | return (← written e, "")
  unless room matches .str _ "room" do return (← written e, "")
  let (t, { loops, other, handed, never }) ← (turnOf room).run { loops := #[(room, {})] }
  let loops := loops.filter (·.1 != room)
  if t.again.isNone && loops.isEmpty && other.isEmpty && !handed && !never then
    if t.ends.blocks == 0 && t.ends.texts == 0 && t.ends.numbers == 0 then return (toString t.ends.boxes, "")
    return (← written e, t.ends.words)
  -- `half.making_loop.room` is about a `loop`.
  let env ← getEnv
  let rec short (n : Name) : String := match n with
    -- One that nobody proved to end has its code in `f.run`.
    | .str f "run" => if env.contains (f ++ `within) then short f else "run"
    -- `halve.arm.room` is about `halve`, and there's nothing called `halve.arm`.
    | .str f s => if env.contains n || f.isAnonymous then ((s.dropPrefix? "making_").map (·.copy)).getD s else short f
    | n => n.toString
  let one (n : Name) (t : Turn) : String := s!"{(t.again.getD {}).words} for each turn of `{short n.getPrefix}`" ++ if t.ends == {} then "" else s!" and {t.ends.words} at its end"
  let all := (if t.again.isSome then #[one room t] else if t.ends == {} then #[] else #[s!"{t.ends.words} once"]) ++ (loops.filter fun (_, t) => t.again != some {} || t.ends != {} || !handed).map (fun (n, t) => one n t) ++ (if handed then #["what the functions need that it gets, and it always fails if too little of the stack is left for them"] else #[]) ++ other.map (s!"and `{·}`") ++
    if never then #["and it always fails if a number gets too big for a word"] else #[]
  return (← written e, ", ".intercalate all.toList)

/-- What `f.cost` says, for people. A function without code has none. -/
def costOf? (c : Computer) (f : Name) : MetaM (Option Said) := do
  let some value := (← getEnv).find? (f ++ c.names ++ `cost) >>= (·.value?) | return none
  lambdaTelescope value fun _ cost => do
    let (``Cost.mk, #[bytes, stack, room]) := cost.getAppFnArgs | return none
    let said : Said := { bytes := ← written bytes, stack := ← written stack, room := none }
    unless room.isAppOf ``Option.some do return some said
    let (room, turns) ← sayRoom room.appArg!
    return some { said with room := some room, turns }

def boxesOf (what n : String) : String :=
  if n == "0" then s!"no {what}" else if n == "1" then s!"1 box of {what}" else if n.isNat then s!"{n} boxes of {what}" else s!"at most `{n}` boxes of {what}"

/-- In plain words. -/
def Said.words (s : Said) : String :=
  s!"{s.bytes} bytes of code, {boxesOf "stack" s.stack}, " ++ match s.room with
    | some n => (if n.isNat && n != "0" then "at most " else "") ++ boxesOf "new memory" n ++ if s.turns == "" then "" else s!" ({s.turns})"
    | none => "and the claim doesn't say how much new memory"

/-- The C that the claim about `f` trusts, and how much of the stack somebody said that it needs. The number in `f.cost` has that in it, and nobody has proved it. -/
def trustedC (compiled : Name) : MetaM (List (Name × Nat)) := do
  let env ← getEnv
  let some info := env.find? compiled | return []
  return (trusted info.type).filterMap fun code => match (callees.getState env).find? code.getPrefix with
    | some { isC := true, stack, trusts } => some (trusts[0]?.getD code.getPrefix, stack)
    | _ => none

/-- What has to be true about the C for the numbers to be right: `if 'square' needs at most 0 boxes of stack`. There's nothing if there's no C. -/
def ifC (cs : List (Name × Nat)) : String :=
  if cs.isEmpty then "" else "if " ++ " and ".intercalate (cs.map fun (g, n) => s!"'{g}' needs at most {if n = 1 then "1 box" else s!"{n} boxes"} of stack")

/-- How sure that is. -/
def howSure (cs : List (Name × Nat)) : String :=
  if cs.isEmpty then "That's proved" else s!"That's proved {ifC cs}. {if cs.length = 1 then "It's C, and that number is" else "They're C, and those numbers are"} somebody's word, so nobody has proved {if cs.length = 1 then "it" else "them"}"

/-- What rests on no unfinished proof, as far as somebody has looked. What one function needs, the next one often needs too, and nobody has to look through it twice. -/
initialize finished : EnvExtension NameSet ← registerEnvExtension (pure {})

/-- Did somebody leave a proof in `f` unfinished? Then nothing about its code is proved either. -/
partial def unfinished (f : Name) : MetaM Bool := do
  let env := (← getEnv).setExporting false
  let rec go (seen : NameSet) : List Name → MetaM (Option NameSet)
    | [] => return some seen
    | c :: rest => do
      if seen.contains c then return ← go seen rest
      let seen := seen.insert c
      -- Lean knows already what something from another file rests on.
      if (env.getModuleIdxFor? c).isSome then
        if (← collectAxioms c).contains ``sorryAx then return none
        return ← go seen rest
      if c == ``sorryAx then return none
      match env.checked.get.find? c with
      | some i => go seen (i.type.getUsedConstants.toList ++ (i.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList) ++ (if let .inductInfo i := i then i.ctors else []) ++ rest)
      | none => go seen rest
  let some seen ← go (finished.getState env) [f] | return true
  modifyEnv (finished.setState · seen)
  return false

/-- Say it when somebody hovers over this piece of the command, below what they'd see there anyway. -/
def sayOnHover (at_ : Syntax) (f : Name) (words : String) : MetaM Unit := do
  if at_.getPos?.isNone then return
  let doc := (← findDocString? (← getEnv) f).elim words (·.trimAsciiEnd.copy ++ "\n\n" ++ words)
  let doc := s!"```lean\n{(← PrettyPrinter.ppSignature f).fmt.pretty}\n```\n***\n{doc}"
  let info := .ofDelabTermInfo { elaborator := .anonymous, stx := at_, lctx := {}, expectedType? := none, expr := mkConst f, mkDocString? := some fun _ => return doc, explicit := false }
  -- If there are two for the same place, the editor shows the first one.
  if (← getInfoState).enabled then modifyInfoState fun s => { s with trees := [InfoTree.node info {}].toPArray' ++ s.trees }

/-- Make the costs of a function that has just been compiled, and say them where people look. There can be more than one version of a function, and then each has a name of its own behind the function's name. -/
def withCost (c : Computer) (at_ : Syntax) (f : Name) (version : Name := .anonymous) : MetaM Unit := do
  addCost c f version
  let some said ← costOf? c (f ++ version) | throwError "I can't read what '{f}' costs."
  let of (part : Name) := f ++ version ++ c.names ++ part
  let words := said.words
  let cs ← trustedC (of `compiled)
  let names := s!"`{f}`"
  let isOpen ← unfinished f
  let sure := if isOpen then s!"That isn't proved, because somebody left a proof in {names} unfinished" else howSure cs
  let proved := if isOpen then "not proved, because of an unfinished proof" else s!"proved{if cs.isEmpty then "" else " " ++ ifC cs}"
  for part in [`code, `compiled] do
    let doc := (← findDocString? (← getEnv) (of part)).getD ""
    addDocStringCore (of part) s!"{doc}\n\nIt costs {words}. {sure}. The proof is `{(of `cost_holds).toString}`."
  addDocStringCore (of `cost) s!"What the {c.name} machine code of {names} costs: {words}.\n\n`{(of `cost_holds).toString}` proves it{if cs.isEmpty then "" else ", " ++ ifC cs}."
  addDocStringCore (of `cost_holds) s!"The {c.name} machine code of {names} needs no more than `{(of `cost).toString}` says."
  sayOnHover at_ f s!"For {c.name}, {proved}: {words}."

end Compile.Costs
end LeanLean
