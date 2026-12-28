import LeanLean.Wasm.Target
import Tests.Random
import Tests.Wasm

/-! Writes test cases for `compare_wasm.py`: what our description of WebAssembly says that a module does, which modules it says that an engine takes, and which instructions our decoder sees in random bytes.
One case per line. -/

open LeanLean Wasm Tests

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def hex (xs : List Byte) : String := String.ofList <| xs.flatMap fun b => [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]
def oneOf {α : Type} [Inhabited α] (xs : List α) : IO α := return xs[← below xs.length]!
def chance (n : Nat) : IO Bool := return (← below n) = 0

/-- The way that LLVM writes it. -/
def spelled : Instr → String
  | .get i => s!"local.get {i.toNat}"
  | .set i => s!"local.set {i.toNat}"
  | .tee i => s!"local.tee {i.toNat}"
  | .const v => s!"i64.const {v.toInt}"
  | .work o => "i64." ++ match o with
    | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div_u" | .rem => "rem_u" | .and => "and" | .or => "or" | .xor => "xor" | .shl => "shl" | .shr => "shr_u" | .eq => "eq" | .lt => "lt_u"
  | .select => "select"
  | .wrap => "i32.wrap_i64"
  | .extend => "i64.extend_i32_u"
  | .load i => s!"i64.load8_u {i.toNat}"
  | .loadWord i => s!"i64.load {i.toNat}"
  | .store i => s!"i64.store8 {i.toNat}"
  | .storeWord i => s!"i64.store {i.toNat}"
  | .when => "if"
  | .done => "end"
  | .call f => s!"call {f.toNat}"
  | .ret => "return"
  | .jump f => s!"return_call {f.toNat}"
  | .locals n => s!"locals {n.toNat}"

/-! ## Running a module -/

/-- What's in a box before the start. The script fills the memory with the same bytes. -/
def before (a : Word) : Byte := BitVec.ofNat 8 (a.toNat * 7 + a.toNat / 256 * 13 + 5)

/-- The boxes that a store writes to. -/
def written (c : Core) : Instr → List Word
  | .store i => match c.now.pile with | _ :: y :: _ => [y + i.setWidth 64] | _ => []
  | .storeWord i => match c.now.pile with | _ :: y :: _ => (List.range 8).map fun k => y + i.setWidth 64 + BitVec.ofNat 64 k | _ => []
  | _ => []

/-- How a run ended: the answers, the boxes that were written to with what's in them, how much room for calls it took, and how many steps. If it stopped before it was back, there are no answers. -/
structure End where
  answers : Option (List Word)
  boxes : List (Word × Byte)
  most : Nat
  steps : Nat

/-- Our description, one step after the other. The bytes stand in an array here, because looking them up in the list each time would take far too long. Now and then this asks `machine.step` itself if it says the same. -/
def follow (c : Core) (steps : Nat) : IO (Option End) := do
  let bytes := c.file.bytes.toArray
  let out := (c.waiting.head?.map (·.place)).getD 0
  let mut s : Core × Mem 64 := (c, before)
  let mut boxes := []
  let mut least := c.left
  for n in [0:steps] do
    if s.1.now.place = out then
      let some f := c.file.head? | throw (.userError "There's no function 0.")
      unless s.1.gave.length = f.gives do throw (.userError "The function gave another number of answers.")
      -- The answers are where a claim looks for them.
      return some ⟨some ((fromJS.answer.take f.gives).map (· s.1)), boxes.eraseDups.map fun a => (a, s.2 a), c.left - least, n⟩
    let next ← if s.1.now.place = 0 then pure ((machine.step s).map (·.1)) else do
      let place := s.1.now.place.toNat
      let i := Instr.decode fun k => bytes[place + k]?.getD 0
      if let some i := i then boxes := written s.1 i ++ boxes
      let next := i.bind (s.1.exec s.2)
      if ← chance 100 then
        let same : Bool := match machine.step s, next with
          | some ((c, _), _), some (c', _) => c.now.place == c'.now.place && c.now.pile == c'.now.pile && c.now.locals == c'.now.locals && c.left == c'.left
          | none, none => true
          | _, _ => false
        unless same do throw (.userError "This isn't what `machine.step` does.")
      pure next
    match next with
    | some t => s := t; least := min least t.1.left
    | none => return some ⟨none, boxes.eraseDups.map fun a => (a, s.2 a), c.left - least, n⟩
  return none

def begin_ (m : Module) (args : List Word) (left pages : Nat) : Core :=
  ⟨m, ⟨0, 0, args, [], 0⟩, [⟨0, BitVec.ofNat 64 (2 ^ 40), [], [], 0⟩], [], left, min (pages * 65536) (2 ^ 32 - 1)⟩

/-! ## Which modules an engine takes -/

/-- Does the engine's rule for `select` matter here? That instruction also takes two short numbers. Ours is only for long ones. -/
def selects (m : Module) : Bool := m.any (·.code.contains .select)

/-- Is there something after a `return` or a `return_call`, where nothing ever gets? Safari's engine doesn't look at that closely. -/
def neverRuns (m : Module) : Bool := m.any fun f => (f.code.zip (f.code.drop 1)).any fun
  | (.ret, .done) | (.jump _, .done) => false
  | (.ret, _) | (.jump _, _) => true
  | _ => false

def tryFine (m : Module) : IO Unit := IO.println s!"fine;{hex m.bytes};{if decide m.Fine then 1 else 0};{if selects m then 1 else 0};{if neverRuns m then 1 else 0}"

/-! ## One run -/

/-- Write down one run. There's far more room for calls than it can need. -/
def tryRun (what : String) (m : Module) (args : List Word) (pages : Nat) (left : Nat := 2 ^ 30) : IO Bool := do
  -- All of these should be fine. If our description says no, the engines get to say what they think of it.
  unless decide m.Fine do
    tryFine m
    return false
  let c := begin_ m args left pages
  -- And so are the arguments.
  unless (fromJS.argument.take args.length).map (· c) = args do throw (.userError "The arguments aren't where a claim has them.")
  let some e ← follow c 3000 | return false
  let answers := match e.answers with | none => "stop" | some (l : List Word) => numbers (l.map BitVec.toNat)
  IO.println s!"run;{what};{hex m.bytes};{numbers (args.map BitVec.toNat)};{pages};{answers};{numbers (e.boxes.flatMap fun (a, b) => [a.toNat, b.toNat])}"
  return true

/-! ## One instruction at a time

A function gets everything that's in the state as arguments, does one instruction, and gives all of it back: what's on the pile and what's in every local. So anything that the instruction does shows. -/

/-- Bring the pile into a state where only long numbers are on it, and give back everything: first the pile, then the locals. An engine doesn't let anybody look below a short number, so each one becomes a long one first. -/
def giveAll (kinds : List Wasm.Kind) (locals : Nat) : Function :=
  let n := kinds.length
  -- The top of the pile goes to a fresh local, and so on down. Then all of them come back in order.
  let down := (List.range n).flatMap fun k => (if kinds[k]? = some .short then [Instr.extend] else []) ++ [.set (BitVec.ofNat 32 (locals + k))]
  let up := (List.range (n + locals)).map fun k => Instr.get (BitVec.ofNat 32 (if k < n then locals + (n - 1 - k) else k - n))
  ⟨locals, n, n + locals, down ++ up⟩

/-- A function that gets `kinds.length` numbers for the pile, the lowest first, and then `locals` others. It puts the first ones on the pile, and then does `code`. `then_` is what's on the pile after that. -/
def around (kinds : List Wasm.Kind) (locals : Nat) (code : List Instr) (then_ : List Wasm.Kind) : Function :=
  let n := kinds.length
  let all := giveAll then_ (n + locals)
  let push := (List.range n).flatMap fun k => Instr.get (BitVec.ofNat 32 k) :: if kinds[n - 1 - k]? = some .short then [.wrap] else []
  { all with code := push ++ code ++ all.code }

/-- A number for an address: often close to the start or the end of the memory, or to 2³². -/
def address (pages : Nat) : IO Nat := do
  match ← below 5 with
  | 0 => below 20
  | 1 => return pages * 65536 - (← below (min 20 (pages * 65536 + 1)))
  | 2 => return 2 ^ 32 - 1 - (← below 20)
  | _ => below (pages * 65536 + 1)

/-- An address and an `i` for a load or a store. Together they're often right at the edge. -/
def spot (pages : Nat) : IO (Word × BitVec 32) := do
  let a ← address pages
  match ← below 4 with
  | 0 => return (BitVec.ofNat 64 a, 0)
  | 1 => return (BitVec.ofNat 64 a, BitVec.ofNat 32 (← oneOf [1, 8, 127, 128, 255, 16383, 16384, 2 ^ 21 - 1, 2 ^ 21, 2 ^ 28 - 1, 2 ^ 28, 2 ^ 32 - 1]))
  | _ => let i ← below (a + 1); return (BitVec.ofNat 64 (a - i), BitVec.ofNat 32 i)

instance : Inhabited Op := ⟨.add⟩
def ops : List Op := [.add, .sub, .mul, .div, .rem, .and, .or, .xor, .shl, .shr, .eq, .lt]

def tryOne : IO Unit := do
  let pages ← oneOf [0, 1, 1, 1, 2]
  let long := number
  let few : IO (BitVec 32) := return BitVec.ofNat 32 (← below 5)
  let one (what : String) (i : Instr) (kinds then_ : List Wasm.Kind) (args : List Word) : IO Unit := do
    let below_ ← long
    -- One more number is on the pile below what the instruction takes, and three more locals are there.
    let f := around (kinds ++ [.long]) 3 [i] (then_ ++ [.long])
    discard <| tryRun what [f] (below_ :: args ++ [← long, ← long, ← long]) pages
  for o in ops do
    let a ← long
    let b ← match ← below 5 with | 0 => pure a | 2 => pure 0 | 1 => pure (BitVec.ofNat 64 (← below 70)) | _ => long
    one (spelled (.work o)) (.work o) [.long, .long] [if o = .eq ∨ o = .lt then .short else .long] [a, b]
  one "local.get" (.get (← few)) [] [.long] []
  one "local.set" (.set (← few)) [.long] [] [← long]
  one "local.tee" (.tee (← few)) [.long] [.long] [← long]
  one "i64.const" (.const (← long)) [] [.long] []
  one "select" .select [.short, .long, .long] [.long] [← long, ← long, ← oneOf [0, 1, 2, 0x80000000, 0x100000000, 0x100000001, ← long]]
  one "i32.wrap_i64" .wrap [.long] [.short] [← long]
  one "i64.extend_i32_u" .extend [.short] [.long] [← long]
  for (what, i) in [("i64.load8_u", Instr.load), ("i64.load", .loadWord)] do
    let (a, j) ← spot pages
    one what (i j) [.short] [.long] [a]
  for (what, i) in [("i64.store8", Instr.store), ("i64.store", .storeWord)] do
    let (a, j) ← spot pages
    one what (i j) [.long, .short] [] [a, ← long]

/-! ## Whole modules

They're made at random, one instruction after the other, and `Known.after` says which one can come next. So an engine has to take all of them. -/

/-- Any instruction, with numbers that make sense here. -/
def anyInstr (functions locals pages : Nat) : IO Instr := do
  let l := return BitVec.ofNat 32 (← below locals)
  let f := return BitVec.ofNat 32 (← below functions)
  match ← below 24 with
  | 0 | 1 | 2 | 3 => return .get (← l)
  | 4 | 5 => return .set (← l)
  | 6 => return .tee (← l)
  | 7 => return .const (← number)
  | 8 => return .const (BitVec.ofNat 64 (← address pages))
  | 9 | 10 | 11 => return .work (← oneOf ops)
  | 12 => return .select
  | 13 | 14 => return .wrap
  | 15 => return .extend
  | 16 => return .load (← spot pages).2
  | 17 => return .loadWord (← spot pages).2
  | 18 => return .store (← spot pages).2
  | 19 => return .storeWord (← spot pages).2
  | 20 | 21 => return .when
  | 22 => return .done
  | _ => match ← below 6 with
    | 0 => return .ret
    | 1 => return .jump (← f)
    | _ => return .call (← f)

/-- What's missing at the end of a function: an `end` for each `if` that's open, and the right number of answers. -/
partial def finish (m : Module) (f : Function) (k : Known) : List Instr :=
  let clean := k.pile.flatMap fun | .long => [Instr.set 0] | .short => [.extend, .set 0]
  if k.outer.isEmpty then
    let extra := k.pile.length - f.gives
    if k.pile.all (· = .long) ∧ k.pile.length ≤ f.gives then List.replicate (f.gives - k.pile.length) (.get 0) else
      if extra > 0 ∨ k.pile.any (· = .short) then clean ++ List.replicate f.gives (.get 0) else []
  else match k.pile.foldl (fun k _ => k) k |> (fun k => ({ k with pile := [] }).after m f .done) with
    | some k => clean ++ .done :: finish m f k
    | none => []

/-- The code of function number `me`. It only calls functions that come after it, so it ends. -/
def anyCode (m : Module) (me pages : Nat) (f : Function) (size : Nat) : IO (List Instr) := do
  let mut code := #[]
  let mut k : Known := {}
  for _ in [0:size] do
    for _ in [0:8] do
      let i ← anyInstr m.length (f.gets + f.more) pages
      let later : Bool := match i with | .call g | .jump g => me < g.toNat | _ => true
      if later then if let some k' := k.after m f i then
        code := code.push i; k := k'
        break
  return code.toList ++ finish m f k

def anyModule (pages : Nat) : IO Module := do
  let kinds ← (List.range (1 + (← below 4))).mapM fun _ => return (⟨1 + (← below 4), ← below 4, ← below 4, []⟩ : Function)
  let mut m := kinds
  for i in List.range kinds.length do
    let some f := kinds[i]? | continue
    m := m.set i { f with code := ← anyCode kinds i pages f (5 + (← below 30)) }
  return m

/-- Function 0 counts down in its first local, and each time it does something else before it calls itself. -/
def counting (pages : Nat) (again : Bool) : IO Module := do
  let gets := 1 + (← below 4)
  let f : Function := ⟨gets, ← below 4, 1 + (← below 3), []⟩
  -- The code in the middle leaves the first local alone.
  let mut mid := #[]
  let mut k : Known := {}
  for _ in [0:(← below 20)] do
    let i ← anyInstr 1 (f.gets + f.more) pages
    let fine := match i with | .set 0 | .tee 0 | .call _ | .jump _ | .ret => false | _ => true
    if fine then if let some k' := k.after [f] f i then mid := mid.push i; k := k'
  let tidy := finish [f] { f with gives := 0 } k |>.map fun | .set 0 => Instr.set (BitVec.ofNat 32 (f.gets + f.more)) | i => i
  let f := { f with more := f.more + 1 }
  let args := [Instr.get 0, .const 1, .work .sub] ++ (List.range (gets - 1)).map fun i => .get (BitVec.ofNat 32 (i + 1))
  let stop := [Instr.get 0, .const 0, .work .eq, .when] ++ (List.replicate f.gives (.get (BitVec.ofNat 32 (gets - 1)))) ++ [.ret, .done]
  let down := if again then [Instr.jump 0] else [Instr.call 0] ++ (List.range (f.gives - 1)).map (fun _ => .work .add) ++ List.replicate (f.gives - 1) (.get (BitVec.ofNat 32 (gets - 1)))
  return [{ f with code := stop ++ mid.toList ++ tidy ++ args ++ down }]

/-! ## Modules that something is wrong with -/

/-- A module that's fine, with one thing changed. -/
def spoiled : IO Module := do
  let m ← anyModule 1
  let at_ ← below m.length
  let some f := m[at_]? | return m
  let j ← below (f.code.length + 1)
  let new ← anyInstr (m.length + 1) (f.gets + f.more + 1) 1
  let f' ← match ← below 9 with
    | 0 => pure { f with gets := f.gets - 1 }
    | 1 => pure { f with gets := f.gets + 1 }
    | 2 => pure { f with gives := f.gives - 1 }
    | 3 => pure { f with gives := f.gives + 1 }
    | 4 => pure { f with more := f.more - 1 }
    | 5 => pure { f with code := f.code.eraseIdx j }
    | 6 => pure { f with code := f.code.set j new }
    | _ => pure { f with code := f.code.take j ++ new :: f.code.drop j }
  return m.set at_ f'

/-- A few instructions that nobody chose with care. -/
def garbage : IO Module := do
  let f ← (List.range (1 + (← below 2))).mapM fun _ => do
    return (⟨← below 3, ← below 2, ← below 3, ← (List.range (← below 7)).mapM fun _ => do
      if ← chance 60 then return .locals 1 else anyInstr 2 3 1⟩ : Function)
  return f

/-- Every row of up to `n` of these instructions, as a function that gives back nothing or one number. That's all the ways to get something small wrong: an `end` too few or too many, or a number that's left over. -/
def small : (n : Nat) → List (List Instr)
  | 0 => [[]]
  | n + 1 => [] :: [Instr.get 0, .wrap, .extend, .work .add, .when, .done, .ret, .jump 0].flatMap fun i => (small n).map (i :: ·)

/-! ## What the bytes are -/

/-- What our decoder sees in some bytes, and how many of them it takes. -/
def tryBytes (xs : List Byte) : IO Unit :=
  let i := Instr.decode fun k => xs[k]?.getD 0
  IO.println s!"bytes;{hex xs};{(i.map fun i => s!"{i.bytes.length} {spelled i}").getD ""}"

def index : IO (BitVec 32) := do
  match ← below 3 with
  | 0 => return BitVec.ofNat 32 (← below 200)
  | 1 => return BitVec.ofNat 32 (2 ^ (← below 33) - (← below 2))
  | _ => return BitVec.ofNat 32 (← below (2 ^ (1 + (← below 32))))

def everyKind : IO (List Instr) := do
  let some v := (← number).toNat |> some | return []
  return ops.map .work ++ [.get (← index), .set (← index), .tee (← index), .const (BitVec.ofNat 64 v), .const (BitVec.ofInt 64 (2 ^ (← below 64)) - BitVec.ofNat 64 (← below 2)), .const (- BitVec.ofNat 64 (2 ^ (← below 64) + (← below 2))),
    .select, .wrap, .extend, .load (← index), .loadWord (← index), .store (← index), .storeWord (← index), .when, .done, .call (← index), .ret, .jump (← index), .locals (← index)]

/-! ## Deep calls -/

/-- A function that calls itself `n` times, one inside the other, and keeps `more` locals and `high` numbers on the pile meanwhile. With `later`, those numbers only go there after the call. It gets `gets` numbers and gives back one. -/
def deep (gets more high : Nat) (later : Bool) : Module :=
  let l (i : Nat) := BitVec.ofNat 32 i
  let fill := (List.range more).flatMap fun i => [Instr.get 0, .const (l i |>.setWidth 64), .work .add, .set (l (gets + i))]
  let push := (List.range high).flatMap fun i => [Instr.get 0, .const (l i |>.setWidth 64), .work .mul]
  let sum := List.replicate high (Instr.work .add)
  let self := [Instr.get 0, .const 1, .work .sub] ++ (List.range (gets - 1)).map (fun i => .get (l (i + 1))) ++ [.call 0]
  [⟨gets, more, 1, [.get 0, .const 0, .work .eq, .when, .const 7, .ret, .done] ++ fill ++ (if later then self ++ push else push ++ self) ++ sum ++
    ((List.range more).flatMap fun i => [.get (l (gets + i)), .work .add]) ++ ((List.range (gets - 1)).flatMap fun i => [.get (l (i + 1)), .work .add])⟩]

/-- Count down to 0, and add 3 each time. The function calls itself at the end. -/
def loop : Module := [⟨2, 0, 1, [.get 0, .const 0, .work .eq, .when, .get 1, .ret, .done, .get 0, .const 1, .work .sub, .get 1, .const 3, .work .add, .jump 0]⟩]

def main : IO Unit := do
  IO.setRandSeed 1
  for _ in [0:60] do tryOne
  -- All of the 4 GB that there can be. The very last box doesn't count for us, so nothing here ends right there.
  for i in [Instr.load, .loadWord, .store, .storeWord] do
    for back in [1, 2, 7, 8, 9, 100] do
      for j in [0, 1, 2 ^ 32 - 200, 2 ^ 32 - 1] do
        let store := match i 0 with | .store _ | .storeWord _ => true | _ => false
        let size := match i 0 with | .loadWord _ | .storeWord _ => 8 | _ => 1
        if j + back ≤ 2 ^ 32 ∧ back ≠ size then
          let f := if store then around [.long, .short] 1 [i (BitVec.ofNat 32 j)] [] else around [.short] 1 [i (BitVec.ofNat 32 j)] [.long]
          let (v, w) := (← number, ← number)
          discard <| tryRun "at the end of 4 GB" [f] (BitVec.ofNat 64 (2 ^ 32 - back - j) :: if store then [v, w] else [w]) 65536
  -- One that takes too long would be left out here. None does, and compare_wasm.py counts them.
  for _ in [0:1500] do
    let pages ← oneOf [0, 1, 1, 2]
    let m ← match ← below 6 with | 0 => counting pages true | 1 => counting pages false | _ => anyModule pages
    let some f := m.head? | continue
    let rounds := BitVec.ofNat 64 (← below 20)
    let args ← (List.range f.gets).mapM fun i => do if i = 0 then return rounds else if ← chance 3 then return BitVec.ofNat 64 (← address pages) else number
    discard <| tryRun "whole" m args pages
  -- The modules in Tests/Wasm.lean, which there are proofs about.
  for (m, args) in [(Tests.Wasm.double, [[0], [5], [2 ^ 63 + 1]]), (Tests.Wasm.twice, [[5], [2 ^ 62 + 3]]), (Tests.Wasm.rounds, [[0], [1], [200]]), (Tests.Wasm.clear, [[1, 0], [10, 65535], [1, 65536]]), (Tests.Wasm.peek, [[5], [65535], [65536]])] do
    for args in args do discard <| tryRun "from Tests/Wasm.lean" m (args.map (BitVec.ofNat 64)) 1
  tryFine Tests.Wasm.refused
  for _ in [0:1500] do tryFine (← spoiled)
  for _ in [0:3000] do tryFine (← garbage)
  for code in small 4 do for gives in [0, 1] do tryFine [⟨1, 0, gives, code⟩]
  -- Right at what an engine has to take, and one more. compare_wasm.py does the two that Lean would take too long for.
  for (gets, more, gives) in [(1000, 0, 0), (1001, 0, 0), (0, 0, 1000), (0, 0, 1001), (1, 49999, 0), (1, 50000, 0), (1000, 49000, 0), (1000, 49001, 0)] do
    tryFine [⟨gets, more, gives, List.replicate gives (.const 1)⟩]
  -- A function can call another one only if there is one, and give back only what the first one gives.
  tryFine []
  for _ in [0:20] do
    for i in ← everyKind do
      tryBytes i.bytes
      for k in List.range (8 * i.bytes.length) do
        tryBytes (i.bytes.mapIdx fun j b => if j = k / 8 then b ^^^ (1 <<< (k % 8)) else b)
  for (gets, more, high) in [(1, 0, 0), (2, 0, 0), (8, 0, 0), (9, 0, 0), (30, 0, 0), (200, 0, 0), (1000, 0, 0), (1, 1, 0), (1, 10, 0), (1, 100, 0), (1, 1000, 0), (1, 5000, 0), (1, 0, 1), (1, 0, 10), (1, 0, 100), (1, 0, 1000), (1, 0, 5000), (5, 5, 5), (20, 20, 20)] do
    for later in if high = 0 then [false] else [false, true] do
      let m := deep gets more high later
      let some f := m.head? | continue
      unless decide m.Fine do throw (.userError "A deep module isn't fine.")
      IO.println s!"deep;{hex m.bytes};{gets};{f.cost m}"
  discard <| tryRun "loop" loop [100, 5] 0
  IO.println s!"limits;{longest} {most}"
  IO.println s!"loop;{hex loop.bytes};100000000 5;300000005"
