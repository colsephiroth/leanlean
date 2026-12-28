import Tests.X86.Choices
import Tests.X86.New
import Tests.X86.Numbers
import Tests.X86.Values
import Tests.X86.Rows
import Tests.X86.Rules
import Tests.X86.Making
import Tests.X86.Named
import Tests.X86.FromLean
import Tests.X86.MakingMore
import Tests.X86.MakingSmall
import Tests.X86.MakingCalls
import Tests.X86.AnySize
import Tests.X86.AnySizeMore
import Tests.X86.Whole
import Tests.X86.WholeMore
import Tests.X86.Single
import Tests.X86.Days
import Tests.X86.WithIO
import Tests.X86.WithIOLoops
import Tests.X86.Letters
import Tests.X86.LettersLook
import Tests.X86.Proofs
import Tests.X86.Decided
import Tests.X86.Unknown
import Tests.X86.Widths
import Tests.X86.Dividing
import Tests.X86.Answers
import Tests.X86.WhichWay
import Tests.X86.Arrays
import Tests.X86.ArrayLoops
import Tests.X86.Texts
import Tests.X86.Catching
import Tests.X86.Handed
import Tests.X86.Refs
import Tests.X86.Fresh
import Tests.X86.FreshMore
import Tests.X86.FreshIO
import Tests.X86.Ways
import Tests.X86.Places
import Tests.X86.Algebra
import Tests.Claims
import WrongX86

/-! Writes test cases for `compare_x86.py`: what our description of x86-64 says that one instruction does from a random state. Every
instruction is there with every choice of registers. `WrongX86.lean` has descriptions that are wrong on purpose, and for each of them there's a case where it shows. Then come the bytes of the compiled functions, each with how much of the stack it says that
it needs, and of the C that some of them trust. One case per line. -/

open LeanLean X86 Tests Tests.X86

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- The script puts a page of memory at each of these places, and nothing right after it. -/
def codePages : List Nat := [0x10000, 0xfffff000, 0x700000000000]
def dataPages : List Nat := [0x20000, 0xffffb000, 0x710000000000]

/-- Room for `n` bytes, often right up against the end of a page. -/
def room (pages : List Nat) (n : Nat) : IO Word := do
  let at_ ← if (← below 2) = 0 then pure (4096 - n) else below (4097 - n)
  return BitVec.ofNat 64 (pages[← below pages.length]! + at_)

/-- A 2 stands for a flag that nobody knows anything about. -/
def flags (f : Flags) : List Nat := [f.carry, f.parity, f.half, f.zero, f.sign, f.over].map fun f => f.elim 2 Bool.toNat
def core (c : Core) : String := numbers (c.pc.toNat :: flags c.flags ++ ((List.range 16).map fun q => (c.r (BitVec.ofNat 4 q)).toNat) ++ (List.range 16).map fun q => (c.x (BitVec.ofNat 4 q)).toNat)

def name (q : Reg) : String := #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][q.toNat]!
def nameX (q : Reg) : String := s!"xmm{q.toNat}"
def name32 (q : Reg) : String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"][q.toNat]!
def name8 (q : Reg) : String := #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"][q.toNat]!
def place (b : Reg) (i : BitVec 32) (much := "byte") : String :=
  s!"{much} ptr [{name b}{if i = 0 then "" else if i.toInt < 0 then s!" - {-i.toInt}" else s!" + {i.toInt}"}]"
/-- The way that everybody else writes it. -/
def spelled : Instr → String
  | .mov d s => s!"mov {name d}, {name s}"
  | .num d v => s!"mov {name32 d}, {v.toNat}"
  | .add d s => s!"add {name d}, {name s}"
  | .load d b i => s!"movzx {name32 d}, {place b i}"
  | .store b i s => s!"mov {place b i}, {name8 s}"
  | .ret => "ret"
  | .push s => s!"push {name s}"
  | .pop d => s!"pop {name d}"
  | .call i => s!"call {i.toInt}"
  | .sub d s => s!"sub {name d}, {name s}"
  | .low d s => s!"movzx {name32 d}, {name8 s}"
  | .cmp a b => s!"cmp {name a}, {name b}"
  | .jmp i => s!"jmp {i.toInt}"
  | .jne i => s!"jne {i.toInt}"
  | .jae i => s!"jae {i.toInt}"
  | .loadWord d b i => s!"mov {name d}, {place b i "qword"}"
  | .storeWord b i s => s!"mov {place b i "qword"}, {name s}"
  | .mul d s => s!"imul {name d}, {name s}"
  | .div s => s!"div {name s}"
  | .and d s => s!"and {name d}, {name s}"
  | .or d s => s!"or {name d}, {name s}"
  | .xor d s => s!"xor {name d}, {name s}"
  | .not d => s!"not {name d}"
  | .shl d => s!"shl {name d}, cl"
  | .shr d => s!"shr {name d}, cl"
  | .movne d s => s!"cmovne {name d}, {name s}"
  | .addNum d v => s!"add {name d}, {v.toInt}"
  | .subNum d v => s!"sub {name d}, {v.toInt}"
  | .andNum d v => s!"and {name d}, {v.toInt}"
  | .orNum d v => s!"or {name d}, {v.toInt}"
  | .cmpNum a v => s!"cmp {name a}, {v.toInt}"
  | .shlNum d n => s!"shl {name d}, {n.toNat}"
  | .shrNum d n => s!"shr {name d}, {n.toNat}"
  | .low32 d s => s!"mov {name32 d}, {name32 s}"
  | .jmpReg s => s!"jmp {name s}"
  | .movp d s => s!"cmovp {name d}, {name s}"
  | .toPoint x s => s!"movq {nameX x}, {name s}"
  | .ofPoint d x => s!"movq {name d}, {nameX x}"
  | .reckon op x y => s!"{match op with | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .sqrt => "sqrt"}sd {nameX x}, {nameX y}"
  | .ask what x y => s!"cmp{match what with | .same => "eq" | .below => "lt" | .atMost => "le"}sd {nameX x}, {nameX y}"
  | .order x y => s!"ucomisd {nameX x}, {nameX y}"
  | .ofWhole x s => s!"cvtsi2sd {nameX x}, {name s}"
  | .toWhole d x => s!"cvttsd2si {name d}, {nameX x}"

def claims : List (Lean.Name × (List Nat → Nat)) := all_claims

/-- What's in memory where nobody put anything else. It looks different everywhere, and the script has the same. -/
def filled (a : Nat) : Nat := (a * a / 7 + 3 * a) % 251

/-- One case, the way the script reads it. First what's there before: the core, the boxes that it has written to, a place in memory, and what's there. Then what a description says: the core after the
instruction, the boxes that change, and all the boxes that the core has written to. Nothing at all means that there's no meaning. A description could be wrong about any box, so this looks at the ones
`around` some places. -/
def line (i : Instr) (c : Core) (m : Mem 64) (spot : Word) (there : List Nat) (around : List Word) (says : WrongX86.Says) : String :=
  let wrote (c : Core) := numbers ((around.filter c.wrote).map (·.toNat))
  let after := match says with
    | none => ";;"
    | some (c', m') => s!"{core c'};{numbers ((around.filter fun a => m' a != m a).flatMap fun (a : Word) => [a.toNat, (m' a).toNat])};{wrote c'}"
  s!"{spelled i};{numbers (i.bytes.map (·.toNat))};{core c};{wrote c};{spot.toNat};{numbers there};{after}"

/-- The mistakes that didn't show in any case so far. The second list has the kinds of instructions that came up, each with its own. -/
structure Hidden where
  special : List WrongX86.Wrong
  kinds   : Std.HashMap Nat (String × List (String × (WrongX86.Says → Core → Word → Option WrongX86.Says)))

def tryOne (hidden : IO.Ref Hidden) (i : Instr) : IO Unit := do
  let mut regs ← (List.range 16).mapM fun _ => number
  let mut points ← (List.range 16).mapM fun _ => return (← Points.pair).1
  -- The numbers inside of instructions are big, so without this the answer is hardly ever close to 0.
  if ← oneIn 2 then
    let near := BitVec.ofNat 64 (← below 3) - 1
    regs := match i with
      | .cmpNum a v | .subNum a v => regs.set a.toNat (v.signExtend 64 + near)
      | .addNum a v => regs.set a.toNat (- v.signExtend 64 + near)
      | .cmp a b | .sub a b => regs.set a.toNat (regs[b.toNat]! + near)
      | .add a b => regs.set a.toNat (- regs[b.toNat]! + near)
      | .orNum a _ => regs.set a.toNat (near + 1)
      | _ => regs
  let pc ← room codePages i.bytes.length
  -- What has to be in memory, and where: one byte or eight for a load or a store, and eight for the stack. The others get a place too, to see that they leave it alone.
  let size := match i with | .load .. | .store .. => 1 | .loadWord .. | .storeWord .. | .ret | .pop _ | .push _ | .call _ => 8 | _ => 0
  let spot ← room dataPages (max size 1)
  let mut there ← (List.range size).mapM fun _ => below 256
  match i with
    | .load _ b k | .store b k _ | .loadWord _ b k | .storeWord b k _ => regs := regs.set b.toNat (spot - k.signExtend 64)
    | .pop _ => regs := regs.set 4 spot
    | .push _ | .call _ => regs := regs.set 4 (spot + 8)
    | .ret =>
      regs := regs.set 4 spot
      -- An address that a program may jump to.
      let back ← below (2 ^ 47)
      there := (List.range 8).map fun k => back / 256 ^ k % 256
    | .div s =>
      -- The chip only does this if the answer fits in one register, so if `rdx` is below the number that it divides by. In the other cases, it has to refuse.
      if ← oneIn 2 then
        if regs[s.toNat]! = 0 then regs := regs.set s.toNat 1
        regs := regs.set 2 (regs[2]! % regs[s.toNat]!)
      else if ← oneIn 4 then regs := regs.set s.toNat 0
    | .jmpReg s => regs := regs.set s.toNat (← below (2 ^ 47))
    | .reckon _ x y | .ask _ x y | .order x y =>
      let (a, b) ← Points.pair
      points := (points.set x.toNat a).set y.toNat b
      if (match i with | .reckon .. => false | _ => true) && (← oneIn 4) then points := points.set x.toNat points[y.toNat]!
    | .ofWhole _ s => regs := regs.set s.toNat (← Points.whole)
    -- Often one that fits.
    | .toWhole _ x => if ← oneIn 2 then points := points.set x.toNat (Points.withExponent points[x.toNat]! (1010 + (← below 80)))
    | _ => pure ()
  -- Sometimes, nobody knows some of the flags.
  let unknown ← oneIn 4
  let bit : IO (Option Bool) := do if unknown && (← oneIn 2) then return none else return some (← oneIn 2)
  -- The core has written to one box already. If that's one of the instruction's own, it can't run it.
  let old ← do if ← oneIn 16 then pure (pc + BitVec.ofNat 64 (← below i.bytes.length)) else pure (spot + BitVec.ofNat 64 (← below 24) - 8)
  let r := regs.toArray
  let xs := points.toArray
  let c : Core := ⟨fun q => r[q.toNat]!, pc, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun a => a = old, fun q => xs[q.toNat]!⟩
  let code := i.bytes.toArray
  let was := there.toArray
  let m : Mem 64 := fun a =>
    if (a - pc).toNat < code.size then code[(a - pc).toNat]! else BitVec.ofNat 8 (was[(a - spot).toNat]?.getD (filled a.toNat))
  -- The script leaves the setting for numbers with a point as every program has it.
  let says : WrongX86.Says := (hereIn true c m).map fun i => c.exec m i
  let near (a : Word) (n : Nat) : List Word := (List.range (n + 8)).map fun k => a + BitVec.ofNat 64 k - 8
  let further ← if ← oneIn 4 then pure (near r[4]! 8 ++ near pc 8 ++ near r[← below 16]! 8 ++ near r[← below 16]! 8) else pure []
  let around := old :: near spot 16 ++ further
  let ours := line i c m spot there around says
  IO.println s!"step;{ours}"
  -- Which of the mistakes show here?
  let h ← hidden.get
  let mut still := []
  for w in h.special do
    match w.says says c m i with
    | some wrong =>
      let theirs := line i c m spot there around wrong
      if theirs = ours then still := w :: still else IO.println s!"wrong;{w.what};{theirs}"
    | none => still := w :: still
  let (kind, left) := h.kinds.getD i.ctorIdx ((((toString (repr i)).splitOn " ").head!.splitOn ".").getLast!, WrongX86.anyKind.filter fun w => w.1 ∉ WrongX86.never i)
  let mut left' := []
  for w in left do
    match w.2 says c spot with
    | some wrong =>
      let theirs := line i c m spot there around wrong
      if theirs = ours then left' := w :: left' else IO.println s!"wrong;{kind}: {w.1};{theirs}"
    | none => left' := w :: left'
  hidden.set ⟨still.reverse, h.kinds.insert i.ctorIdx (kind, left'.reverse)⟩

def main : IO Unit := do
  IO.setRandSeed 1
  let hidden ← IO.mkRef ⟨WrongX86.special, {}⟩
  let tryOne := tryOne hidden
  let regs := (List.range 16).map (BitVec.ofNat 4)
  let far : IO (BitVec 32) := do
    match ← below 3 with
    | 0 => return BitVec.ofNat 32 (← below (2 ^ 32))
    | 1 => return BitVec.ofNat 32 (← below 5000)
    | _ => return - BitVec.ofNat 32 (← below 5000)
  for _ in [0:6] do
    for a in regs do
      for _ in [0:16] do tryOne (.num a (← far))
      for b in regs do
        tryOne (.mov a b)
        for _ in [0:4] do
          tryOne (.add a b)
          tryOne (.sub a b)
          tryOne (.cmp a b)
        tryOne (.low a b)
        tryOne (.toPoint a b)
        tryOne (.ofPoint a b)
        for op in [Point.Calc.add, .sub, .mul, .div, .sqrt] do
          for _ in [0:2] do tryOne (.reckon op a b)
        for what in [Point.Ask.same, .below, .atMost] do tryOne (.ask what a b)
        for _ in [0:2] do
          tryOne (.order a b)
          tryOne (.ofWhole a b)
          tryOne (.toWhole a b)
          tryOne (.movp a b)
        tryOne (.load a b (← far))
        tryOne (.store a (← far) b)
        tryOne (.loadWord a b (← far))
        tryOne (.storeWord a (← far) b)
        for _ in [0:2] do
          tryOne (.mul a b)
          tryOne (.and a b)
          tryOne (.or a b)
          tryOne (.xor a b)
          tryOne (.movne a b)
          tryOne (.low32 a b)
      for _ in [0:4] do
        tryOne (.push a)
        tryOne (.pop a)
      tryOne (.not a)
      tryOne (.orNum a 0)
      for _ in [0:4] do tryOne (.jmpReg a)
      for _ in [0:16] do
        tryOne (.div a)
        tryOne (.shl a)
        tryOne (.shr a)
        tryOne (.shlNum a (BitVec.ofNat 6 (← below 64)))
        tryOne (.shrNum a (BitVec.ofNat 6 (← below 64)))
        for _ in [0:4] do
          tryOne (.addNum a (← far))
          tryOne (.subNum a (← far))
          tryOne (.andNum a (← far))
          tryOne (.orNum a (← far))
          tryOne (.cmpNum a (← far))
    for _ in [0:200] do
      tryOne .ret
      tryOne (.call (← far))
      tryOne (.jmp (← far))
      for _ in [0:2] do
        tryOne (.jne (← far))
        tryOne (.jae (← far))
  let h ← hidden.get
  let left := h.special.map (·.what) ++ h.kinds.toList.flatMap fun (_, kind, ws) => ws.map fun w => s!"{kind}: {w.1}"
  unless left.isEmpty do throw (.userError s!"No case shows what's wrong with these descriptions: {left}")
  for (name, f, code) in [("double", ``double, double.code), ("quadruple", ``quadruple, quadruple.code), ("plusTen", ``plusTen, plusTen.code),
      ("plusMany", ``plusMany, plusMany.code), ("good", ``good, good.code), ("four", ``four, four.code), ("same", ``same, same.code),
      ("raise", ``Flag.raise, Flag.raise.code), ("first", ``first, first.code), ("sumOfThree", ``sumOfThree, sumOfThree.code),
      ("lengthOf", ``lengthOf, lengthOf.code), ("lendsThenWrites", ``lendsThenWrites, lendsThenWrites.code), ("swapTwo", ``swapTwo, swapTwo.code),
      ("countUp", ``countUp, countUp.code), ("isRaised", ``Flag.isRaised, Flag.isRaised.code), ("tripled", ``tripled, tripled.code),
      ("nineTimes", ``nineTimes, nineTimes.code), ("thirteenTimes", ``thirteenTimes, thirteenTimes.code),
      ("eightyOneTimes", ``eightyOneTimes, eightyOneTimes.code), ("lendsInBetween", ``lendsInBetween, lendsInBetween.code),
      ("lendsItOn", ``lendsItOn, lendsItOn.code), ("polynomial", ``polynomial, polynomial.code), ("polynomialTwice", ``polynomialTwice, polynomialTwice.code),
      ("stamp", ``stamp, stamp.code), ("square", ``square, square.code), ("checksum", ``checksum, checksum.code),
      ("addThree", ``addThree, addThree.code), ("copyByte", ``copyByte, copyByte.code), ("sixNumbers", ``sixNumbers, sixNumbers.code),
      ("turnsThemAround", ``turnsThemAround, turnsThemAround.code), ("larger", ``larger, larger.code), ("inOrder", ``inOrder, inOrder.code),
      ("describe", ``describe, describe.code), ("isLetter", ``isLetter, isLetter.code), ("byteOr", ``byteOr, byteOr.code), ("maybe", ``maybe, maybe.code),
      ("chooseThenWrite", ``chooseThenWrite, chooseThenWrite.code), ("gcd", ``gcd, gcd.code), ("total", ``total, total.code), ("equal", ``equal, equal.code),
      ("fill", ``fill, fill.code), ("countDown", ``countDown, countDown.code), ("sumTo", ``sumTo, sumTo.code), ("fib", ``fib, fib.code),
      ("sumBoth", ``sumBoth, sumBoth.code), ("totalFor", ``totalFor, totalFor.code), ("firstFew", ``firstFew, firstFew.code),
      ("countFirst", ``countFirst, countFirst.code), ("fillFor", ``fillFor, fillFor.code), ("checksumToo", ``checksumToo, checksumToo.code),
      ("product", ``product, product.code), ("lowByte", ``lowByte, lowByte.code), ("lowTwo", ``lowTwo, lowTwo.code), ("lowFour", ``lowFour, lowFour.code), ("atMost64", ``atMost64, atMost64.code), ("nextByte", ``nextByte, nextByte.code), ("withSign", ``withSign, withSign.code), ("lowOnes", ``lowOnes, lowOnes.code), ("smallOnes", ``smallOnes, smallOnes.code), ("factorial", ``factorial, factorial.code), ("dots", ``dots, dots.code), ("dotted", ``dotted, dotted.code),
      ("tenth", ``Tests.tenth, Tests.tenth.code), ("eighths", ``Tests.eighths, Tests.eighths.code), ("bigNumber", ``Tests.bigNumber, Tests.bigNumber.code), ("nearEdges", ``Tests.nearEdges, Tests.nearEdges.code), ("nearEdgesDown", ``Tests.nearEdgesDown, Tests.nearEdgesDown.code), ("masks", ``Tests.masks, Tests.masks.code), ("orThem", ``Tests.orThem, Tests.orThem.code), ("moves", ``Tests.moves, Tests.moves.code), ("between", ``Tests.between, Tests.between.code),
      ("triple", ``triple, triple.code), ("area", ``area, area.code), ("divide", ``Tests.divide, Tests.divide.code), ("average", ``average, average.code), ("roundUp", ``roundUp, roundUp.code), ("euclid", ``euclid, euclid.code), ("digits", ``digits, digits.code), ("power", ``power, power.code), ("blend", ``blend, blend.code), ("rotate", ``rotate, rotate.code), ("ones", ``ones, ones.code), ("twoBytes", ``twoBytes, twoBytes.code), ("fnv", ``fnv, fnv.code), ("bytes", ``Tests.bytes, Tests.bytes.code), ("hexDigit", ``hexDigit, hexDigit.code), ("shiftRight", ``shiftRight, shiftRight.code), ("shiftBoth", ``shiftBoth, shiftBoth.code), ("natBits", ``Tests.natBits, Tests.natBits.code), ("twice", ``Tests.Making.twice, Tests.Making.twice.code), ("commonOf", ``Tests.Making.commonOf, Tests.Making.commonOf.code), ("natMix", ``natMix, natMix.code),
      ("exactChange", ``exactChange, exactChange.code), ("twiceIfSmall", ``twiceIfSmall, twiceIfSmall.code), ("discount", ``discount, discount.code), ("quarterOf", ``quarterOf, quarterOf.code), ("percentAtMost", ``percentAtMost, percentAtMost.code), ("upTo", ``upTo, upTo.code), ("itemAt", ``itemAt, itemAt.code)] do
    IO.println s!"code;{name};{← stacks claims f};{numbers (code.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.Named do
    IO.println s!"code;Named.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.FromLean do
    IO.println s!"code;FromLean.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- The heap, and the functions that ask it for memory.
  for (name, f, code) in [("make", ``Heap.make, Heap.make.code), ("new", ``Heap.new, Heap.new.code), ("back", ``Heap.back, Heap.back.code), ("copy", ``Tests.copy, Tests.copy.code),
      ("twoBlocks", ``twoBlocks, twoBlocks.code), ("orSmaller", ``orSmaller, orSmaller.code), ("twoCopies", ``twoCopies, twoCopies.code), ("many", ``many, many.code),
      ("deep", ``Tests.deep, Tests.deep.code), ("grow", ``grow, grow.code), ("replace", ``replace, replace.code), ("atMost", ``atMost, atMost.code),
      ("isThereRoom", ``isThereRoom, isThereRoom.code), ("sizeOnly", ``sizeOnly, sizeOnly.code), ("justSayNo", ``justSayNo, justSayNo.code),
      ("readThenFree", ``readThenFree, readThenFree.code)] do
    IO.println s!"heap;{name};{← stacks claims f};{numbers (code.map (·.toNat))}"
  -- Functions that look at lists and at types of their own.
  for (name, f, bytes) in codes_of Tests.Values do
    IO.println s!"value;Values.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that look at arrays, bytes and strings.
  for (name, f, bytes) in codes_of Tests.Rows do
    IO.println s!"row;Rows.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new values.
  for (name, f, bytes) in codes_of Tests.Making do
    IO.println s!"make;{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- A whole part of Lean itself, and formulas to try it on. The answers come from the same function when Lean compiles it.
  IO.println s!"algebra;Expr.toPoly;{← stacks claims ``Lean.Grind.CommRing.Expr.toPoly};{numbers (Lean.Grind.CommRing.Expr.toPoly.code.map (·.toNat))}"
  for e in ← Algebra.formulas do IO.println s!"formula;{Algebra.sayFormula e};{Algebra.sayPoly e.toPoly}"
  -- Functions that work with references.
  for (name, f, bytes) in codes_of Tests.Refs do
    IO.println s!"refs;Refs.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that get another function, and the ones to hand over. The stack is what they need if a call of what they get needs as much as the greediest of those.
  for (name, f, bytes) in codes_of Tests.Handed do
    IO.println s!"hand;Handed.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new ones: their own code, and the code of those. The first line is the code that calls a function by its word.
  IO.println s!"new;Fresh.call;0;{numbers (X86.handed.map (·.toNat))};"
  for ((name, f, bytes), block) in (codes_of Tests.Fresh).zip (blocks_of Tests.Fresh) do
    IO.println s!"new;Fresh.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))};{numbers (block.map (·.toNat))}"
  -- If something goes wrong above, this is missing, and the script stops.
  IO.println "end"
