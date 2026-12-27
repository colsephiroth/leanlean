import Tests.X86.Program
import Tests.X86.Life
import Tests.Claims

/-! Writes test cases for `compare_linux.py`: what our description says that Linux does when a program asks it to write something or to wait, what it makes of a program file, and
what our programs do from their first instruction to their last. One case per line. -/

open LeanLean X86 Linux Tests Tests.X86

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- The same as in the script: where the text to write is, and how much there is. -/
def textAt : Nat := 0x20000
def textSize : Nat := 8192
/-- What's in memory there. It has to look different everywhere. -/
def filled (a : Nat) : Nat := (a * a / 7 + 3 * a) % 251
/-- Where the instruction is. -/
def askAt : Nat := 0x10000

/-- A 2 stands for a flag that nobody knows anything about. -/
def flags (f : Flags) : List Nat := [f.carry, f.parity, f.half, f.zero, f.sign, f.over].map fun f => f.elim 2 Bool.toNat
def core (c : Core) : String := numbers (c.pc.toNat :: flags c.flags ++ (List.range 16).map fun q => (c.r (BitVec.ofNat 4 q)).toNat)
def reply (r : Reply) : String := numbers [r.took, r.error.elim 0 (·.val + 1), r.rcx.toNat, r.r11.toNat]
def bytes (bs : List Byte) : String := numbers (bs.map (·.toNat))
/-- What came out, whether Linux said no, the number that the program left, if it quit, and how long it waited. -/
def events (es : List Event) : String :=
  let quit := es.findSome? fun | .quit e => some e.toNat | _ => none
  let waited := (es.map fun | .waited n => n | _ => 0).sum
  s!"{bytes (output es)};{if es.contains .refused then 1 else 0};{quit.elim "" toString};{waited}"

/-- One write, from any registers. -/
def askOnce (count : Nat) (r : Reply) : IO Unit := do
  let regs ← (List.range 16).mapM fun _ => number
  let from_ := textAt + (← below (textSize - count + 1))
  let regs := (((regs.set 0 1).set 7 1).set 6 (BitVec.ofNat 64 from_)).set 2 (BitVec.ofNat 64 count)
  let bit := return some ((← below 2) = 0)
  let c : Core := ⟨fun q => regs[q.toNat]!, BitVec.ofNat 64 askAt, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun _ => false⟩
  let m : Mem 64 := fun a => if a.toNat = askAt then 0x0f else if a.toNat = askAt + 1 then 0x05 else BitVec.ofNat 8 (filled a.toNat)
  let some ((p, _), es) := process.step (⟨c, fun _ => r, false⟩, m) | throw (.userError "stuck")
  IO.println s!"ask;{core c};{core p.core};{reply r};{events es}"

/-- One wait, from any registers. -/
def waitOnce (seconds nanos : Nat) (r : Reply) : IO Unit := do
  let regs ← (List.range 16).mapM fun _ => number
  let at_ := textAt + (← below (textSize - 15))
  let regs := ((regs.set 0 35).set 6 0).set 7 (BitVec.ofNat 64 at_)
  let bit := return some ((← below 2) = 0)
  let c : Core := ⟨fun q => regs[q.toNat]!, BitVec.ofNat 64 askAt, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun _ => false⟩
  let time := little 8 seconds ++ little 8 nanos
  let m : Mem 64 := fun a => if a.toNat = askAt then 0x0f else if a.toNat = askAt + 1 then 0x05 else if at_ ≤ a.toNat ∧ a.toNat < at_ + 16 then time[a.toNat - at_]! else 0
  let some ((p, _), es) := process.step (⟨c, fun _ => r, false⟩, m) | throw (.userError "stuck")
  IO.println s!"wait;{core c};{core p.core};{reply r};{events es};{bytes time}"

/-- What Linux should make of this file. -/
def load (name : String) (f : List Byte) : IO Unit := do
  let some i := loads f | throw (.userError s!"{name} doesn't load")
  let parts := i.parts.map fun p => numbers [p.place.toNat, p.bytes.length, if p.mayWrite then 1 else 0] ++ "," ++ bytes (if p.mayWrite then [] else p.bytes)
  IO.println s!"load;{name};{bytes f};{i.entry.toNat};{"/".intercalate parts}"

/-- A file with any parts that `loads` knows, and not just the two that `file` makes: pieces of the file that begin in the middle of a page, and several blocks of memory. -/
def anyFile : IO (List Byte) := do
  let count := 1 + (← below 5)
  let front := 64 + 56 * count
  let mut place := 0x10000 + page * (← below 100)
  let mut entries := []
  let mut data := []
  for _ in [0:count] do
    let size := 1 + (← below 9000)
    let entry (kind rights offset place inFile inMemory : Nat) := little 4 kind ++ little 4 rights ++ little 8 offset ++ little 8 place ++ little 8 place ++ little 8 inFile ++ little 8 inMemory ++ little 8 page
    match ← below 5 with
    | 0 | 1 =>
      entries := entries ++ entry 1 6 0 place 0 size
    | 2 => entries := entries ++ entry 0x6474e551 6 0 0 0 0
    | _ =>
      let gap ← below 300
      let offset := front + data.length + gap
      let size := size / 10 + 1
      entries := entries ++ entry 1 5 offset (place + offset % page) size size
      data := data ++ List.replicate gap 0xcc ++ (← (List.range size).mapM fun _ => return BitVec.ofNat 8 (← below 256))
      place := place + page
    place := (place + size + page) / page * page + page * (← below 50)
  -- Where it begins doesn't have to be a place that anybody can go to. The script never lets it take a step.
  let begin_ := 0x10000 + (← below 100000)
  return [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ little 8 0 ++ little 2 2 ++ little 2 62 ++ little 4 1 ++ little 8 begin_ ++ little 8 64 ++ little 8 0 ++ little 4 0 ++
    little 2 64 ++ little 2 56 ++ little 2 count ++ little 2 0 ++ little 2 0 ++ little 2 0 ++ entries ++ data

/-- A program with this many entries in front. All but the first two are about the stack, and say the same thing. -/
def manyEntries (count : Nat) : List Byte :=
  let front := 64 + 56 * count
  let entry (kind rights place inFile inMemory : Nat) := little 4 kind ++ little 4 rights ++ little 8 0 ++ little 8 place ++ little 8 place ++ little 8 inFile ++ little 8 inMemory ++ little 8 page
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ little 8 0 ++ little 2 2 ++ little 2 62 ++ little 4 1 ++ little 8 (fileAt + front) ++ little 8 64 ++ little 8 0 ++ little 4 0 ++
    little 2 64 ++ little 2 56 ++ little 2 count ++ little 2 0 ++ little 2 0 ++ little 2 0 ++
    entry 1 5 fileAt (front + 1) (front + 1) ++ entry 1 6 memoryAt 0 16 ++ (List.replicate (count - 2) (entry 0x6474e551 6 0 0 0)).flatten ++ [0xcc]

/-- Linux doesn't start this file, and we don't say that it does. -/
def refuse (name : String) (f : List Byte) : IO Unit := do
  if (loads f).isSome then throw (.userError s!"{name} loads")
  IO.println s!"refuse;{name};{bytes f}"

/-- A whole run of a program, from any registers: the core before each step, what Linux is going to say, and what comes out. -/
def run (name : String) (f : List Byte) (replies : List Reply) : IO Unit := do
  let some i := loads f | throw (.userError s!"{name} doesn't load")
  let regs ← (List.range 16).mapM fun _ => number
  let parts := i.parts.toArray.map fun p => (p.place.toNat, p.bytes.toArray)
  -- Quicker than looking through lists, and the same.
  let first : Mem 64 := fun a => (parts.findSome? fun (place, bytes) => bytes[a.toNat - place]?.filter fun _ => place ≤ a.toNat).getD 0xcc
  let mut now : Std.HashMap Nat Byte := {}
  let mut p : Process := ⟨⟨fun q => regs[q.toNat]!, i.entry, .unknown, fun _ => false⟩, fun k => replies[k]?.getD ⟨2 ^ 64, none, 0, 0⟩, false⟩
  let mut cores := #[core p.core]
  let mut all := []
  while !p.over do
    let known := now
    let m : Mem 64 := fun a => known[a.toNat]?.getD (first a)
    let some i := (here p.core m).map some <|> (if p.core.Asks m then some none else none) | throw (.userError s!"{name} is stuck")
    let some ((q, m'), es) := process.step (p, m) | throw (.userError s!"{name} is stuck")
    -- Which boxes changed? Only a call, a push and a store do that, and it's near one of the registers.
    if let some i := i then
      let spots : List Word := match i with
        | .call _ | .push _ => (List.range 8).map fun k => p.core.r rsp - 8 + BitVec.ofNat 64 k
        | .store b k _ => [p.core.r b + k.signExtend 64]
        | .storeWord b k _ => (List.range 8).map fun n => p.core.r b + k.signExtend 64 + BitVec.ofNat 64 n
        | _ => []
      for a in spots do now := now.insert a.toNat (m' a)
    -- What the registers were like doesn't matter any more, only what's in them.
    let r := (List.range 16).toArray.map fun k => q.core.r (BitVec.ofNat 4 k)
    p := { q with core := { q.core with r := fun k => r[k.toNat]!, wrote := fun _ => false } }
    all := all ++ es
    cores := cores.push (core p.core)
  IO.println s!"run;{name};{"/".intercalate (replies.map reply)};{events all};{"/".intercalate cores.toList}"

/-- The whole programs, each with the normal Lean program next to it. The ones that show pictures are here too. -/
def programs : List (String × IO Unit × List Byte) := Program.all ++ [("life", Life.main, Life.main.file)]

def main : IO Unit := do
  IO.setRandSeed 1
  -- The whole files. The script starts them right away, and here the ordinary Lean programs run at the same time, because one of them takes a while.
  let mut said := []
  for (name, program, file) in programs do
    IO.println s!"file;{name};{bytes file}"
    said := said ++ [(name, ← IO.asTask (prio := .dedicated) do return (← IO.FS.withIsolatedStreams program).1)]
  (← IO.getStdout).flush
  let word := return BitVec.ofNat 64 (← below (2 ^ 64))
  let yes (took : Nat) : IO Reply := return ⟨took, none, ← word, ← word⟩
  let no (e : Nat) (_ : 0 < e ∧ e ≤ 4095) : IO Reply := return ⟨0, some ⟨e - 1, by omega⟩, ← word, ← word⟩
  for i in [0:400] do
    let count ← below (if i % 10 = 0 then textSize + 1 else 100)
    askOnce count (← yes (← below (count + 10)))
    -- EBADF: nothing is open there. EFBIG: the file may not get any bigger. ENOSPC: the disk is full.
    if 0 < count then
      askOnce count (← no 9 (by decide))
      askOnce count (← no 27 (by decide))
      askOnce count (← no 28 (by decide))
  -- Up to two thousandths of a second, and twice more than a whole one. EFAULT: Linux can't look there.
  for _ in [0:200] do
    waitOnce 0 (← below 2000000) (← yes 0)
    waitOnce 0 (← below 2000000) (← no 14 (by decide))
  waitOnce 1 0 (← yes 0)
  waitOnce 1 (← below 1000) (← yes 0)
  for (name, _, file) in programs do load name file
  for i in [0:60] do
    let f ← anyFile
    if (loads f).isSome then load s!"any{i}" f
  -- The entries may take 65536 bytes at most.
  load "most" (manyEntries 1170)
  refuse "tooMany" (manyEntries 1171)
  for (name, _, f) in programs do
    unless name = "tenThousand" || name = "life" do
      for i in [0:12] do
        let replies ← (List.range 25).mapM fun k => do
          match ← below 12 with
          | 0 => if i < 6 then yes 1 else no 14 (by decide)
          | 1 => if i < 6 || k = 0 then yes 1 else yes 0
          | 2 | 3 | 4 => yes ((← below 20) + 1)
          | _ => yes 1
        run name f replies
      run name f []
  -- What the ordinary Lean programs print.
  for (name, text) in said do IO.println s!"said;{name};{bytes (asBytes (← IO.ofExcept text.get))}"
