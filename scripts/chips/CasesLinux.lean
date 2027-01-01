import Tests.X86.Program
import Tests.Claims
import chips.WrongLinux

/-! Writes test cases for `compare_linux.py`: what our description says that Linux does when a program asks it to write something or to wait, what it makes of a program file, and
what our programs do from their first instruction to their last. `WrongLinux.lean` has descriptions that are wrong on purpose, and for each of them there's a case where it shows. One case per line. -/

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
/-- The same with the registers for numbers with a point behind it: the lower halves, and then the upper ones. -/
def wholeCore (c : Core) : String := s!"{core c} {numbers ([c.x, c.upper].flatMap fun f => (List.range 16).map fun q => (f (BitVec.ofNat 4 q)).toNat)}"
def reply (r : Reply) : String := numbers [r.took, r.error.elim 0 (·.val + 1), r.rcx.toNat, r.r11.toNat]
def bytes (bs : List Byte) : String := numbers (bs.map (·.toNat))
/-- What came out, whether Linux said no, the number that the program left, if it quit, and how long it waited. -/
def events (es : List Event) : String :=
  let quit := es.findSome? fun | .quit e => some e.toNat | _ => none
  let waited := (es.map fun | .waited n => n | _ => 0).sum
  s!"{bytes (output es)};{if es.contains .refused then 1 else 0};{quit.elim "" toString};{waited}"

/-- The mistakes that didn't show in any case so far, in what Linux does when a program asks for something, and in what it makes of a file. -/
structure Hidden where
  asks   : List WrongLinux.Wrong := WrongLinux.asks
  images : List (String × (Image → Option Image)) := WrongLinux.images

/-- One question for Linux, from any registers but the ones that say what it is, and what our description says to it. `time` is what's at the address in `rdi`, if it's a wait. Nothing at all in the place of an answer
means that it has no meaning. -/
def askOnce (hidden : IO.Ref Hidden) (these : List (Reg × Word)) (w : Wish) (r : Reply) (time : List Byte := []) : IO Unit := do
  let regs := these.foldl (fun l (q, v) => l.set q.toNat v) (← (List.range 16).mapM fun _ => number)
  let points := (← (List.range 16).mapM fun _ => number).toArray
  let uppers := (← (List.range 16).mapM fun _ => number).toArray
  let bit := return some (← oneIn 2)
  -- Sometimes the core has written those two bytes itself. Then it can't run them.
  let own ← oneIn 32
  let c : Core := ⟨fun q => regs[q.toNat]!, BitVec.ofNat 64 askAt, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun a => own && a.toNat = askAt, fun q => points[q.toNat]!, fun q => uppers[q.toNat]!⟩
  let spot := (c.r rdi).toNat
  let m : Mem 64 := fun a => if a.toNat = askAt then 0x0f else if a.toNat = askAt + 1 then 0x05 else if spot ≤ a.toNat ∧ a.toNat < spot + time.length then time[a.toNat - spot]! else BitVec.ofNat 8 (filled a.toNat)
  let p : Process := ⟨c, fun _ => r, false⟩
  let says := process.step (p, m)
  let around := [c.r rsi, c.r rdi, c.r rsp, c.r rsi + c.r rdx].flatMap fun a => (List.range 24).map fun k => a + BitVec.ofNat 64 k - 8
  let line (says : WrongLinux.Says) : String :=
    let after := match says with
      | none => ";;;;;"
      | some ((q, m'), es) => s!"{wholeCore q.core};{events es};{numbers ((around.filter fun a => m' a != m a).flatMap fun (a : Word) => [a.toNat, (m' a).toNat])}"
    s!"ask;{wholeCore c};{if own then 1 else 0};{bytes time};{reply r};{after}"
  let ours := line says
  IO.println ours
  let h ← hidden.get
  let mut still := []
  for x in h.asks do
    match x.says says p m w with
    | some wrong => if line wrong = ours then still := x :: still else IO.println s!"wrong;{x.what};{line wrong}"
    | none => still := x :: still
  hidden.set { h with asks := still.reverse }

/-- A write of `count` bytes. -/
def writeOnce (hidden : IO.Ref Hidden) (count : Nat) (r : Reply) (to : Word := 1) : IO Unit := do
  let from_ := BitVec.ofNat 64 (textAt + (← below (textSize - count + 1)))
  askOnce hidden [(rax, 1), (rdi, to), (rsi, from_), (rdx, BitVec.ofNat 64 count)] (.write from_ count) r

/-- A wait. -/
def waitOnce (hidden : IO.Ref Hidden) (seconds nanos : Nat) (r : Reply) : IO Unit := do
  let at_ := BitVec.ofNat 64 (textAt + (← below (textSize - 15)))
  askOnce hidden [(rax, 35), (rsi, 0), (rdi, at_)] (.wait at_) r (little 8 seconds ++ little 8 nanos)

/-- What Linux should make of this file. Bytes that are all 0 stay out of the line. -/
def load (hidden : IO.Ref Hidden) (name : String) (f : List Byte) : IO Unit := do
  let some i := loads f | throw (.userError s!"{name} doesn't load")
  let line (i : Image) : String :=
    let parts := i.parts.map fun p => numbers [p.place.toNat, p.bytes.length, if p.mayWrite then 1 else 0] ++ "," ++ bytes (if p.bytes.all (· = 0) then [] else p.bytes)
    s!"load;{name};{bytes f};{i.entry.toNat};{"/".intercalate parts}"
  IO.println (line i)
  let h ← hidden.get
  let mut still := []
  for (what, wrong) in h.images do
    match wrong i with
    | some wrong => IO.println s!"wrong;{what};{line wrong}"
    | none => still := (what, wrong) :: still
  hidden.set { h with images := still.reverse }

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
  IO.println s!"wrong;a file: this is one that Linux starts;load;{name};{bytes f};4194304;"

/-- A whole run of a program, from any registers: the core before each step, what Linux is going to say, and what comes out. -/
def run (name : String) (f : List Byte) (replies : List Reply) (wrong := false) : IO Unit := do
  let some i := loads f | throw (.userError s!"{name} doesn't load")
  let regs ← (List.range 16).mapM fun _ => number
  let parts := i.parts.toArray.map fun p => (p.place.toNat, p.bytes.toArray)
  -- Quicker than looking through lists, and the same.
  let first : Mem 64 := fun a => (parts.findSome? fun (place, bytes) => bytes[a.toNat - place]?.filter fun _ => place ≤ a.toNat).getD 0xcc
  let mut now : Std.HashMap Nat Byte := {}
  let mut p : Process := ⟨⟨fun q => regs[q.toNat]!, i.entry, .unknown, fun _ => false, fun _ => 0, fun _ => 0⟩, fun k => replies[k]?.getD ⟨2 ^ 64, none, 0, 0⟩, false⟩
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
  let line (es : List Event) (cores : Array String) := s!"run;{name};{"/".intercalate (replies.map reply)};{events es};{"/".intercalate cores.toList}"
  IO.println (line all cores)
  -- And the same run with something wrong in it. It's here because the steps of a run are compared in a loop of their own.
  if wrong then
    let tampered (what : String) (f : Event → List Event) := (what, all.flatMap f, cores)
    for (what, es, cs) in [tampered "a run: the last letter doesn't come out" (fun | .wrote bs => [.wrote bs.dropLast] | e => [e]), tampered "a run: there was a no" (fun | .quit e => [.refused, .quit e] | e => [e]),
        tampered "a run: it leaves another number" (fun | .quit e => [.quit (e + 1)] | e => [e]), tampered "a run: waits are a billionth of a second longer" (fun | .waited n => [.waited (n + 1)] | e => [e]),
        ("a run: it's over one step earlier", all, cores.pop), ("a run: one more step", all, cores.push cores.back!),
        ("a run: something else is in a register for one step", all, cores.set! (cores.size / 2) (cores[cores.size / 2]! ++ "1"))] do
      if es != all || cs != cores then IO.println s!"wrong;{what};{line es cs}"

/-- The whole programs, each with the normal Lean program next to it. -/
def programs : List (String × IO Unit × List Byte) := Program.all

def main : IO Unit := do
  newNumbers
  -- The whole files. The script starts them right away, and here the ordinary Lean programs run at the same time, because one of them takes a while.
  let mut said := []
  for (name, program, file) in programs do
    IO.println s!"file;{name};{bytes file}"
    said := said ++ [(name, ← IO.asTask (prio := .dedicated) do return (← IO.FS.withIsolatedStreams program).1)]
  (← IO.getStdout).flush
  let word := return BitVec.ofNat 64 (← below (2 ^ 64))
  let yes (took : Nat) : IO Reply := return ⟨took, none, ← word, ← word⟩
  let no (e : Nat) (_ : 0 < e ∧ e ≤ 4095) : IO Reply := return ⟨0, some ⟨e - 1, by omega⟩, ← word, ← word⟩
  let hidden ← IO.mkRef ({} : Hidden)
  let writeOnce (count : Nat) (r : Reply) := writeOnce hidden count r
  let waitOnce := waitOnce hidden
  let load := load hidden
  for i in [0:400] do
    let count ← below (if i % 10 = 0 then textSize + 1 else 100)
    writeOnce count (← yes (← below (count + 10)))
    -- EBADF: nothing is open there. EFBIG: the file may not get any bigger. ENOSPC: the disk is full.
    if 0 < count then
      writeOnce count (← no 9 (by decide))
      writeOnce count (← no 27 (by decide))
      writeOnce count (← no 28 (by decide))
  -- Linux takes nothing, because there's nothing. By chance alone, that doesn't come up every time.
  for _ in [0:5] do writeOnce 0 (← yes 0)
  -- Nothing is open there, and we don't say what happens.
  for _ in [0:20] do _root_.writeOnce hidden (← below 100) (← yes 100) (to := 77)
  -- Up to two thousandths of a second, and twice more than a whole one. EFAULT: Linux can't look there.
  for _ in [0:200] do
    waitOnce 0 (← below 2000000) (← yes 0)
    waitOnce 0 (← below 2000000) (← no 14 (by decide))
  waitOnce 1 0 (← yes 0)
  waitOnce 1 (← below 1000) (← yes 0)
  -- Linux doesn't take a whole second of nanoseconds, or a negative number of seconds.
  waitOnce 0 1000000000 (← yes 0)
  for _ in [0:20] do
    waitOnce (← below 3) (1000000000 + (← below (2 ^ 64 - 1000000000))) (← yes 0)
    waitOnce (2 ^ 63 + (← below (2 ^ 63))) (← below 1000000000) (← yes 0)
  for _ in [0:20] do
    let code ← number
    askOnce hidden [(rax, 231), (rdi, code)] (.quit (code.setWidth 8)) (← yes 0)
  for (name, _, file) in programs do load name file
  for i in [0:60] do
    let f ← anyFile
    if (loads f).isSome then load s!"any{i}" f
  -- The entries may take 65536 bytes at most.
  load "most" (manyEntries 1170)
  refuse "tooMany" (manyEntries 1171)
  let h ← hidden.get
  let left := h.asks.map (·.what) ++ h.images.map (·.1)
  unless left.isEmpty do throw (.userError s!"No case shows what's wrong with these descriptions: {left}")
  for (name, _, f) in programs do
    unless name = "tenThousand" do
      for i in [0:12] do
        let replies ← (List.range 25).mapM fun k => do
          match ← below 12 with
          | 0 => if i < 6 then yes 1 else no 14 (by decide)
          | 1 => if i < 6 || k = 0 then yes 1 else yes 0
          | 2 | 3 | 4 => yes ((← below 20) + 1)
          | _ => yes 1
        run name f replies
      run name f [] (wrong := name = "countdown")
  -- What the ordinary Lean programs print.
  for (name, text) in said do IO.println s!"said;{name};{bytes (asBytes (← IO.ofExcept text.get))}"
  -- If something goes wrong above, this is missing, and the script stops.
  IO.println "end"
