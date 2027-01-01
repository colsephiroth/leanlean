import LeanLean.Machine.X86.File

/-! Descriptions of Linux that are wrong on purpose, for `CasesLinux.lean`. It's the same as in `WrongX86.lean`: each one has a mistake that somebody could make, `CasesLinux.lean` finds a case where it shows, and
`compare_linux.py` has to notice it on a real Linux. Nothing here is used for a proof. -/

namespace WrongLinux
open LeanLean X86 Linux

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- What a description says about one step that asks Linux for something. `none` means that it has no meaning. -/
abbrev Says := Option ((Process × Mem 64) × List Event)

/-- What's wrong with it, and what it says in place of ours. `none` on the outside means that it says the same as ours there. The first `Says` is ours, and `Wish` is what the program asks for. -/
structure Wrong where
  what : String
  says : Says → Process → Mem 64 → Wish → Option Says

def events (f : List Event → List Event) (ours : Says) : Option Says := ours.map fun (s, es) => some (s, f es)
def core (f : Core → Core) (ours : Says) : Option Says := ours.map fun ((p, m), es) => some (({ p with core := f p.core }, m), es)
def memory (f : Mem 64 → Mem 64) (ours : Says) : Option Says := ours.map fun ((p, m), es) => some ((p, f m), es)
def isError (w : Word) : Bool := w.toInt < 0

def asks : List Wrong := [
  -- What a program gets back.
  ⟨"an error comes back without a minus", fun o _ _ _ => core (fun c => if isError (c.r rax) then c.set rax (- c.r rax) else c) o⟩,
  ⟨"an error comes back as -1", fun o _ _ _ => core (fun c => if isError (c.r rax) then c.set rax (-1) else c) o⟩,
  ⟨"write: says that it took everything", fun o _ _ w => match w with | .write _ n => core (fun c => if isError (c.r rax) then c else c.set rax (BitVec.ofNat 64 n)) o | _ => none⟩,
  ⟨"write: gives back 0 when all went well", fun o _ _ w => match w with | .write .. => core (fun c => if isError (c.r rax) then c else c.set rax 0) o | _ => none⟩,
  ⟨"wait: gives back how long it was", fun o _ m w => match w with | .wait a => core (fun c => if isError (c.r rax) then c else c.set rax (BitVec.ofNat 64 (nanosAt m a))) o | _ => none⟩,
  ⟨"rcx stays as it was", fun o p _ _ => core (·.set rcx (p.core.r rcx)) o⟩,
  ⟨"r11 stays as it was", fun o p _ _ => core (·.set 11 (p.core.r 11)) o⟩,
  ⟨"rdx is what's left to write", fun o _ _ w => match w with | .write _ n => core (fun c => c.set rdx (BitVec.ofNat 64 n - c.r rax)) o | _ => none⟩,
  ⟨"it cleans up rdi", fun o _ _ _ => core (·.set rdi 0) o⟩,
  ⟨"it cleans up the registers for numbers with a point", fun o _ _ _ => core (fun c => { c with x := fun _ => 0 }) o⟩,
  ⟨"it keeps only the lower halves of them", fun o _ _ _ => core (fun c => { c with upper := fun _ => 0 }) o⟩,
  ⟨"the flags stay, and nobody promises that", fun o p _ _ => core (fun c => { c with flags := p.core.flags }) o⟩,
  ⟨"it asks again", fun o p _ _ => core (fun c => { c with pc := p.core.pc }) o⟩,
  -- What somebody outside sees.
  ⟨"nobody hears of a no", fun o _ _ _ => events (·.filter (· != .refused)) o⟩,
  ⟨"it's always a no", fun o _ _ _ => events (fun es => if es.contains .refused then es else es ++ [.refused]) o⟩,
  ⟨"write: taking nothing of nothing is a no", fun o _ _ w => match w with | .write _ 0 => events (· ++ [.refused]) o | _ => none⟩,
  ⟨"write: taking nothing isn't a no", fun o p _ w => match w with | .write _ n => if (p.replies 0).error.isNone ∧ (p.replies 0).much n = 0 then events (·.filter (· != .refused)) o else none | _ => none⟩,
  ⟨"write: everything comes out, whatever Linux takes", fun o _ m w => match w with | .write a n => events (fun es => .wrote (bytesAt m a n) :: es.drop 1) o | _ => none⟩,
  ⟨"write: the last byte doesn't come out", fun o _ _ w => match w with | .write .. => events (·.map fun | .wrote bs => .wrote bs.dropLast | e => e) o | _ => none⟩,
  ⟨"write: begins one byte further", fun o p m w => match w with | .write a n => events (fun es => .wrote (bytesAt m (a + 1) ((p.replies 0).much n)) :: es.drop 1) o | _ => none⟩,
  ⟨"write: nothing comes out", fun o _ _ w => match w with | .write .. => events (·.drop 1) o | _ => none⟩,
  ⟨"write: the program is over then", fun o _ _ w => match w with | .write .. => o.map fun ((p, m), es) => some (({ p with over := true }, m), es ++ [.quit 0]) | _ => none⟩,
  ⟨"write: changes the text", fun o _ _ w => match w with | .write a _ => memory (fun m b => if b = a then m b + 1 else m b) o | _ => none⟩,
  ⟨"write: to any other place comes out too", fun o p m w => match w with
    | .write .. => if o.isNone ∧ !p.core.wrote p.core.pc then some (some ((p.ask m (.write (p.core.r rsi) (p.core.r rdx).toNat)).1 |> (·, m), [.wrote (bytesAt m (p.core.r rsi) (p.core.r rdx).toNat)])) else none | _ => none⟩,
  ⟨"wait: only the nanoseconds count", fun o _ m w => match w with | .wait a => events (·.map fun | .waited _ => .waited (wordAt m (a + 8)).toNat | e => e) o | _ => none⟩,
  ⟨"wait: the seconds are thousandths", fun o _ m w => match w with | .wait a => events (·.map fun | .waited _ => .waited (1000000 * (wordAt m a).toNat + (wordAt m (a + 8)).toNat) | e => e) o | _ => none⟩,
  ⟨"wait: the nanoseconds come first", fun o _ m w => match w with | .wait a => events (·.map fun | .waited _ => .waited (1000000000 * (wordAt m (a + 8)).toNat + (wordAt m a).toNat) | e => e) o | _ => none⟩,
  ⟨"wait: nobody hears of it", fun o _ _ w => match w with | .wait _ => events (fun _ => []) o | _ => none⟩,
  ⟨"wait: a no is a wait too", fun o _ m w => match w with | .wait a => events (·.map fun | .refused => .waited (nanosAt m a) | e => e) o | _ => none⟩,
  ⟨"wait: writes down how much is left", fun o _ _ w => match w with | .wait a => memory (fun m => putWord (putWord m a 0) (a + 8) 0) o | _ => none⟩,
  ⟨"wait: any number of nanoseconds will do", fun o p m w => match w with | .wait a => if o.isNone ∧ !p.core.wrote p.core.pc ∧ (wordAt m a).toNat < 2 ^ 63 then some (some (((p.ask m w).1, m), (p.ask m w).2)) else none | _ => none⟩,
  ⟨"wait: any number of seconds will do", fun o p m w => match w with | .wait a => if o.isNone ∧ !p.core.wrote p.core.pc ∧ (wordAt m (a + 8)).toNat < 1000000000 then some (some (((p.ask m w).1, m), (p.ask m w).2)) else none | _ => none⟩,
  ⟨"quit: always leaves 0", fun o _ _ w => match w with | .quit _ => events (fun _ => [.quit 0]) o | _ => none⟩,
  ⟨"quit: nobody hears of it", fun o _ _ w => match w with | .quit _ => events (fun _ => []) o | _ => none⟩,
  ⟨"quit: the program goes on", fun o p _ w => match w with | .quit _ => o.map fun ((q, m), _) => some (({ q with core := p.core.back 0 0 0, over := false }, m), []) | _ => none⟩,
  ⟨"it runs a syscall that the core has written itself", fun o p m w => if o.isNone ∧ p.core.wrote p.core.pc then some (some (((p.ask m w).1, m), (p.ask m w).2)) else none⟩]

/-- What Linux makes of a file, with something wrong. -/
def images : List (String × (Image → Option Image)) :=
  let first (f : Part → Part) (which : Part → Bool) (i : Image) : Option Image :=
    if i.parts.any which then some { i with parts := i.parts.takeWhile (!which ·) ++ ((i.parts.dropWhile (!which ·)).take 1).map f ++ (i.parts.dropWhile (!which ·)).drop 1 } else none
  [("a file: begins one byte further", fun i => some { i with entry := i.entry + 1 }),
    ("a file: the code is a page further", first (fun p => { p with place := p.place + 4096 }) (!·.mayWrite)),
    ("a file: the last byte of the code is another one", first (fun p => { p with bytes := p.bytes.dropLast ++ [p.bytes.getLast! + 1] }) (!·.mayWrite)),
    ("a file: the program may write to its code", first (fun p => { p with mayWrite := true }) (!·.mayWrite)),
    ("a file: the program may run its memory", first (fun p => { p with mayWrite := false }) (·.mayWrite)),
    ("a file: the memory isn't empty", first (fun p => { p with bytes := p.bytes.map fun _ => 0xcc }) (·.mayWrite)),
    ("a file: the last byte of the memory isn't 0", first (fun p => { p with bytes := p.bytes.dropLast ++ [1] }) (·.mayWrite)),
    ("a file: the memory is a page bigger", first (fun p => { p with bytes := p.bytes ++ List.replicate 4096 0 }) (·.mayWrite)),
    ("a file: there's no memory", fun i => if i.parts.any (·.mayWrite) then some { i with parts := i.parts.filter (!·.mayWrite) } else none),
    ("a file: there's one more part", fun i => some { i with parts := i.parts ++ [⟨0x20000000, [0], true⟩] })]

end WrongLinux
