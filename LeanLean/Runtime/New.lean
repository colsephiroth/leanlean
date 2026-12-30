import LeanLean.Runtime.Heap
import LeanLean.Machine.Run

/-! # Layer 5: functions that ask for new memory

`Buf.new n` asks for `n` boxes, and you use it in a `do` block, like anything else that can go wrong in Lean:

```
def twice (b : @& Buf) : New Buf := do
  let ⟨c, h⟩ ← Buf.new (b.size + b.size)
  …
```

If there isn't enough memory, that's an ordinary error. `try … catch` handles it, and if you don't, whoever called you gets it. Nothing is lost by then: the function's other
blocks are still there, and what nobody can use any more has gone back.

Why isn't `Buf.new n` simply a `Buf`? Because in Lean the same question always has the same answer. Two calls of `Buf.new 16` would be the same block at the same address, and
then somebody could own one block twice. So the type says that a function asks for memory. A function that asks for none doesn't change.

`New α` says what a function wants to do, one step after the other. What comes of that depends on the heap that it gets when it runs, and `Goes` says how. -/

namespace LeanLean

variable {bits : Nat}

/-- A function's answer, if it may ask for new memory on the way.

- `done`: here's the answer.
- `fail`: it stops with an error.
- `ask`: it asks for `n` boxes, and goes on with what it gets, or with the error.
- `back`: it gives a block back, and goes on.
- `make`: it works out a value that may need new cells, and goes on, knowing if there was room. -/
inductive Asks (bits : Nat) (α : Type) : Type where
  | done (answer : α)
  | fail (error : OutOfMemory)
  | ask (n : Nat) (then_ : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits α)
  | back (b : Buf bits) (then_ : Asks bits α)
  | make (then_ : Bool → Asks bits α)

/-- How you write that. It's for a computer with 64-bit addresses, unless you say something else after `α`. -/
abbrev New (α : Type) (bits : Nat := 64) := Asks bits α

namespace Asks
variable {α β : Type}

/-- Do one thing, and then another one with what came of it. An error skips the rest. -/
protected def bind : Asks bits α → (α → Asks bits β) → Asks bits β
  | done a, f => f a
  | fail e, _ => fail e
  | ask n k, f => ask n fun r => (k r).bind f
  | back b k, f => back b (k.bind f)
  | make k, f => make fun r => (k r).bind f

/-- If there's an error, go on with `f`. -/
protected def orElse : Asks bits α → (OutOfMemory → Asks bits α) → Asks bits α
  | done a, _ => done a
  | fail e, f => f e
  | ask n k, f => ask n fun r => (k r).orElse f
  | back b k, f => back b (k.orElse f)
  | make k, f => make fun r => (k r).orElse f

instance : Monad (Asks bits) where
  pure := done
  bind := Asks.bind

instance : MonadExceptOf OutOfMemory (Asks bits) where
  throw := fail
  tryCatch := Asks.orElse

/-- A block of `n'` boxes is one of `n` boxes, if that's the same number. -/
def recount {n n' : Nat} (e : n = n') : Except OutOfMemory {b : Buf bits // b.New n'} → Except OutOfMemory {b : Buf bits // b.New n}
  | .ok b => .ok ⟨b.1, e ▸ b.2⟩
  | .error e => .error e

theorem ask_is {n n' : Nat} (e : n = n') (k : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits α) : ask n k = ask n' fun r => k (recount e r) := by
  subst e; congr 1; funext r; cases r <;> rfl

/-- The end of a function that has this answer, or this error. -/
def ofExcept : Except OutOfMemory α → Asks bits α
  | .ok a => done a
  | .error e => fail e

end Asks

/-- **Ask for a block of `n` boxes.** It's full of zeros, and it's yours. If there isn't enough memory, that's an error, and you can catch it.

You get at least 16 boxes. The second part is the proof of what you got: `h.size : b.size = max n 16`, and `h.zero` says that it's all zeros. -/
def Buf.new (n : Nat) : LeanLean.New {b : Buf bits // b.New n} bits := .ask n Asks.ofExcept

/-- **Give a block back now.** You never have to: what you don't use any more goes back by itself. -/
def Buf.free (b : Buf bits) : LeanLean.New Unit bits := .back b (.done ())

/-- **Work this value out now, and tell me if there's no room for it.**

```
def halfOrNothing (xs : List UInt64) : New (List UInt64) := do
  try make (half xs) catch _ => return []
```

**Math:** make(v) is v, or the error.

**English:** to Lean, `half xs` is simply a value, and nothing can go wrong with it. So `try pure (half xs) catch …` is the same as `pure (half xs)`, and there's nothing to catch. `make` is the
place where it can go wrong. Only then does the function have to have the value in memory. -/
def make {α : Type} (v : α) : LeanLean.New α bits := .make fun room => if room then .done v else .fail .outOfMemory

namespace Asks
variable {α β : Type}

/-! ## What comes of it

This is ordinary math about a function in `New` and a heap. There's no machine in here yet. -/

/-- **Math:** a relation between a function m, a heap h, an answer r and a heap h'. It's the smallest one with:
- done(a), h ⇝ ok a, h
- fail(e), h ⇝ error e, h
- if k(x), h₁ ⇝ r, h', where new(h, n) = (x, h₁), then ask(n, k), h ⇝ r, h'
- if m, h ∪ b ⇝ r, h', then back(b, m), h ⇝ r, h'
- if m, h ∪ b ⇝ r, h' and dom(b) ⊆ all, then m, h ⇝ r, h'

**English:** start `m` with the heap `h`, and it can end with the answer `r` and the heap `h'`. Each time it asks, it gets what the heap has at that moment: a block if there's
one, and the error only if there's none.

The last line is about blocks that the function has forgotten. In Lean you can simply stop using something, and nothing in `m` says so. That block goes back too, and this
relation doesn't say when: at once, or at the end. That's the only thing it leaves open. `all` is all the memory that there was at the start: the function's argument and the heap.
A forgotten block has to be from there, and it isn't in the heap yet, so it's one that the function had. That nobody has it after that, `Runs` says. -/
inductive Goes (all : Address bits → Prop) : Asks bits β → Heap bits → Except OutOfMemory β → Heap bits → Prop where
  | done {a h} : Goes all (.done a) h (.ok a) h
  | fail {e h} : Goes all (.fail e) h (.error e) h
  | ask {n k h r h'} (go : Goes all (k (h.new n).answer) (h.new n).heap r h') : Goes all (.ask n k) h r h'
  | back {b m h r h'} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) (go : Goes all m (h.back b apart keep) r h') :
      Goes all (.back b m) h r h'
  | forget {m h r h'} (b : Buf bits) (mine : ∀ a : Address bits, (Passed.memory b).Has a → all a) (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) (go : Goes all m (h.back b apart keep) r h') :
      Goes all m h r h'

/-- The machine code of a function in `New` does what it says.

**Math:** there are r and h' such that m, h ⇝ r, h' with all = dom(memory(x) ∪ memory(h)), the code comes back from (x, h) with (r, h'), h' is where h was, and every box of memory(x) ∪ memory(h) is in memory(r) ∪ memory(h')

**English:** the code gets its argument `x` and a heap, and it always comes back, with an answer or with the error. Which one it is, is decided by the function and the heap:
the code can't say that memory ran out when it didn't. That it comes back is the same promise as always, `Returns`, with everything in it. So an error is one more answer, and not
another way to end.

Either way, no box is lost. What the function was given, and what it took from the heap, is in its answer or back in the heap. If it's an error, there's nothing in the answer,
so then it's all in the heap. And no box is in both, because `Returns` says so. -/
structure _root_.LeanLean.Runs (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : List Byte) (x : α) (m : Asks bits β) (h : Heap bits) (stack : Nat := 0) : Prop where
  ends : ∃ (r : Except OutOfMemory β) (h' : Heap bits), m.Goes (Passed.memory (x, h)).Has h r h' ∧ Returns T code (x, h) (WithHeap.mk r h') stack ∧ h'.head = h.head ∧
    ∀ a : Address bits, (Passed.memory x).Has a ∨ (Passed.memory h).Has a → (Passed.memory r).Has a ∨ (Passed.memory h').Has a

end Asks

namespace Runs
variable {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] {code : List Byte} {x : α} {m : Asks bits β} {h : Heap bits} {stack : Nat}

/-- What a run comes to: the answer and the heap. -/
structure Is (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : List Byte) (x : α) (m : Asks bits β) (h : Heap bits) (stack : Nat)
    (y : WithHeap (Except OutOfMemory β) bits) : Prop where
  goes    : m.Goes (Passed.memory (x, h)).Has h y.answer y.heap
  returns : Returns T code (x, h) y stack
  head    : y.heap.head = h.head
  keeps   : Compile.Keeps bits (x, h) y

/-- What came of it. -/
noncomputable def result (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : List Byte) (x : α) (m : Asks bits β) (h : Heap bits) (stack : Nat) :
    WithHeap (Except OutOfMemory β) bits := @Classical.epsilon _ ⟨⟨.error .outOfMemory, h⟩⟩ (Is T code x m h stack)

theorem is (r : Runs T code x m h stack) : Is T code x m h stack (result T code x m h stack) :=
  let ⟨a, h', goes, returns, head, keeps⟩ := r.ends
  Classical.epsilon_spec_aux ⟨⟨.error .outOfMemory, h⟩⟩ _ ⟨⟨a, h'⟩, goes, returns, head, fun x hx => (Piece.has_join x).2 (keeps x ((Piece.has_join x).1 hx))⟩

theorem goes (r : Runs T code x m h stack) : m.Goes (Passed.memory (x, h)).Has h (result T code x m h stack).answer (result T code x m h stack).heap := r.is.goes
theorem returns (r : Runs T code x m h stack) : Returns T code (x, h) (result T code x m h stack) stack := r.is.returns
theorem head (r : Runs T code x m h stack) : (result T code x m h stack).heap.head = h.head := r.is.head
theorem keeps (r : Runs T code x m h stack) : Compile.Keeps bits (x, h) (result T code x m h stack) := r.is.keeps

end Runs

namespace Asks
variable {α β : Type}

/-! ## Small steps, for the command -/

/-- `h.back b` without the proofs, so that nobody has to write them down each time. -/
noncomputable def _root_.LeanLean.Heap.after (h : Heap bits) (b : Buf bits) : Heap bits :=
  @dite _ ((Passed.memory h : Piece bits).Apart (Passed.memory b) ∧ Heap.Keepable b.address b.size) (Classical.propDecidable _) (fun k => h.back b k.1 k.2) fun _ => h
theorem _root_.LeanLean.Heap.after_is {h : Heap bits} {b : Buf bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) : h.back b apart keep = h.after b := by
  unfold Heap.after; split
  · rfl
  · rename_i no; exact absurd ⟨apart, keep⟩ no
theorem _root_.LeanLean.Heap.after_head {h : Heap bits} {b : Buf bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) :
    (h.after b).head = h.head := Heap.after_is apart keep ▸ (h.back_right b apart keep).1


variable {all : Address bits → Prop}

namespace Goes

/-- The other way around: what a run says about each kind of start. The heap may be bigger by then, because of blocks that nobody uses any more. -/
theorem of_done {a : β} {h h' : Heap bits} {r : Except OutOfMemory β} (g : (Asks.done a).Goes all h r h') : r = .ok a := by
  generalize e : Asks.done a = m at g
  induction g with
  | done => cases e; rfl
  | forget _ _ _ _ _ ih => exact ih e
  | _ => cases e
theorem of_fail {x : OutOfMemory} {h h' : Heap bits} {r : Except OutOfMemory β} (g : (Asks.fail x : Asks bits β).Goes all h r h') : r = .error x := by
  generalize e : Asks.fail x = m at g
  induction g with
  | fail => cases e; rfl
  | forget _ _ _ _ _ ih => exact ih e
  | _ => cases e
theorem of_ask {n : Nat} {k : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits β} {h h' : Heap bits} {r : Except OutOfMemory β} (g : (Asks.ask n k).Goes all h r h') :
    ∃ h₁ : Heap bits, h₁.head = h.head ∧ (∀ a : Address bits, (Passed.memory h).Has a → (Passed.memory h₁).Has a) ∧ (k (h₁.new n).answer).Goes all (h₁.new n).heap r h' := by
  generalize e : Asks.ask n k = m at g
  induction g with
  | ask go => cases e; exact ⟨_, rfl, fun _ h => h, go⟩
  | forget b _ apart keep _ ih =>
    obtain ⟨h₁, head, more, go⟩ := ih e
    exact ⟨h₁, head.trans (Heap.back_right _ b apart keep).1, fun a ha => more a (((Heap.back_right _ b apart keep).2 a).2 (.inl ha)), go⟩
  | _ => cases e

/-- If a function did all that, and more blocks went back after that, it still did what it says. -/
theorem later {m : Asks bits β} {h h₁ h' : Heap bits} {r₁ r : Except OutOfMemory β} (g : m.Goes all h r₁ h₁) (g' : (ofExcept r₁).Goes all h₁ r h') : m.Goes all h r h' := by
  induction g with
  | done => exact g'
  | fail => exact g'
  | ask _ ih => exact .ask (ih g')
  | back a k _ ih => exact .back a k (ih g')
  | forget b i a k _ ih => exact .forget b i a k (ih g')

theorem bind {m : Asks bits α} {f : α → Asks bits β} {h h₁ h' : Heap bits} {r₁ : Except OutOfMemory α} {r : Except OutOfMemory β} (g : m.Goes all h r₁ h₁)
    (g' : ((ofExcept r₁).bind f).Goes all h₁ r h') : (m.bind f).Goes all h r h' := by
  induction g with
  | done => exact g'
  | fail => exact g'
  | ask _ ih => exact .ask (ih g')
  | back a k _ ih => exact .back a k (ih g')
  | forget b i a k _ ih => exact .forget b i a k (ih g')

theorem orElse {m : Asks bits β} {f : OutOfMemory → Asks bits β} {h h₁ h' : Heap bits} {r₁ r : Except OutOfMemory β} (g : m.Goes all h r₁ h₁)
    (g' : ((ofExcept r₁).orElse f).Goes all h₁ r h') : (m.orElse f).Goes all h r h' := by
  induction g with
  | done => exact g'
  | fail => exact g'
  | ask _ ih => exact .ask (ih g')
  | back a k _ ih => exact .back a k (ih g')
  | forget b i a k _ ih => exact .forget b i a k (ih g')

/-- If it may use that much memory, it may use more. -/
theorem mono {less : Address bits → Prop} {m : Asks bits β} {h h' : Heap bits} {r : Except OutOfMemory β} (g : m.Goes less h r h') (le : ∀ a, less a → all a) : m.Goes all h r h' := by
  induction g with
  | done => exact .done
  | fail => exact .fail
  | ask _ ih => exact .ask ih
  | back a k _ ih => exact .back a k ih
  | forget b i a k _ ih => exact .forget b (fun x h => le x (i x h)) a k ih

/-- The first part of a function in `New` ends somewhere, and the rest goes on from there. -/
theorem of_bind {m : Asks bits α} {f : α → Asks bits β} {h h' : Heap bits} {r : Except OutOfMemory β} (g : (m.bind f).Goes all h r h') :
    ∃ r₁ h₁, m.Goes all h r₁ h₁ ∧ ((ofExcept r₁).bind f).Goes all h₁ r h' := by
  generalize e : m.bind f = n at g
  induction g generalizing m with
  | done => cases m with
    | done a => exact ⟨.ok a, _, .done, e ▸ .done⟩
    | _ => simp [Asks.bind] at e
  | fail => cases m with
    | done a => exact ⟨.ok a, _, .done, e ▸ .fail⟩
    | fail _ => exact ⟨.error _, _, .fail, e ▸ .fail⟩
    | _ => simp [Asks.bind] at e
  | ask go ih => cases m with
    | done a => exact ⟨.ok a, _, .done, e ▸ .ask go⟩
    | ask n k =>
      simp only [Asks.bind, Asks.ask.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨r₁, h₁, g, g'⟩ := ih rfl
      exact ⟨r₁, h₁, .ask g, g'⟩
    | _ => simp [Asks.bind] at e
  | back a k go ih => cases m with
    | done x => exact ⟨.ok x, _, .done, e ▸ .back a k go⟩
    | back b m =>
      simp only [Asks.bind, Asks.back.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨r₁, h₁, g, g'⟩ := ih rfl
      exact ⟨r₁, h₁, .back a k g, g'⟩
    | _ => simp [Asks.bind] at e
  | forget b i a k _ ih =>
    obtain ⟨r₁, h₁, g, g'⟩ := ih e
    exact ⟨r₁, h₁, .forget b i a k g, g'⟩

theorem of_orElse {m : Asks bits β} {f : OutOfMemory → Asks bits β} {h h' : Heap bits} {r : Except OutOfMemory β} (g : (m.orElse f).Goes all h r h') :
    ∃ r₁ h₁, m.Goes all h r₁ h₁ ∧ ((ofExcept r₁).orElse f).Goes all h₁ r h' := by
  generalize e : m.orElse f = n at g
  induction g generalizing m with
  | done => cases m with
    | done a => exact ⟨.ok a, _, .done, e ▸ .done⟩
    | fail _ => exact ⟨.error _, _, .fail, e ▸ .done⟩
    | _ => simp [Asks.orElse] at e
  | fail => cases m with
    | fail _ => exact ⟨.error _, _, .fail, e ▸ .fail⟩
    | _ => simp [Asks.orElse] at e
  | ask go ih => cases m with
    | fail _ => exact ⟨.error _, _, .fail, e ▸ .ask go⟩
    | ask n k =>
      simp only [Asks.orElse, Asks.ask.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨r₁, h₁, g, g'⟩ := ih rfl
      exact ⟨r₁, h₁, .ask g, g'⟩
    | _ => simp [Asks.orElse] at e
  | back a k go ih => cases m with
    | fail _ => exact ⟨.error _, _, .fail, e ▸ .back a k go⟩
    | back b m =>
      simp only [Asks.orElse, Asks.back.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨r₁, h₁, g, g'⟩ := ih rfl
      exact ⟨r₁, h₁, .back a k g, g'⟩
    | _ => simp [Asks.orElse] at e
  | forget b i a k _ ih =>
    obtain ⟨r₁, h₁, g, g'⟩ := ih e
    exact ⟨r₁, h₁, .forget b i a k g, g'⟩

end Goes

/-- **Math:** always(p, m) holds if p(a) for every answer a that m could have, whatever the heap says

**English:** this is how you prove something about a function in `New`: go through it, and don't trust the heap with anything but what `Buf.New` says about a new block. If it ends with
an error, there's nothing to show. -/
def Always (p : β → Prop) : Asks bits β → Prop
  | .done a => p a
  | .fail _ => True
  | .ask _ k => ∀ r, (k r).Always p
  | .back _ m => m.Always p
  | .make k => ∀ r, (k r).Always p

theorem Goes.always {p : β → Prop} {m : Asks bits β} {h h' : Heap bits} {a : β} (g : m.Goes all h (.ok a) h') (is : m.Always p) : p a := by
  generalize e : Except.ok a = r at g
  induction g with
  | done => cases e; exact is
  | fail => cases e
  | ask _ ih => exact ih (is _) e
  | back _ _ _ ih | forget _ _ _ _ _ ih => exact ih is e

/-! ### With values from a pool

A function in `New` can also work with values, like lists. Then there's a pool in the place of the heap, and `make` in the place of `Buf.new`. -/

/-- **Math:** a relation between a function m and an answer r. It's the smallest one with:
- done(a) ⇝ ok a
- fail(e) ⇝ error e
- if k(yes) ⇝ r, then make(k) ⇝ r
- if k(no) ⇝ r and not *enough*, then make(k) ⇝ r

**English:** each `make` gets its value, or it gets the error. The error can come only if there wasn't enough memory to begin with: `enough` says if there was. There's no line for `Buf.new` and for giving a
block back, so a function that does both kinds of thing has no answer here, and no code can have a claim about it. -/
inductive Comes (enough : Prop) : Asks bits β → Except OutOfMemory β → Prop where
  | done {a} : Comes enough (.done a) (.ok a)
  | fail {e} : Comes enough (.fail e) (.error e)
  | yes {k r} (go : Comes enough (k true) r) : Comes enough (.make k) r
  | no {k r} (few : ¬ enough) (go : Comes enough (k false) r) : Comes enough (.make k) r

/-- What it comes to if there's always room. -/
def sure : Asks bits β → Option (Except OutOfMemory β)
  | .done a => some (.ok a)
  | .fail e => some (.error e)
  | .make k => (k true).sure
  | .ask .. | .back .. => none

/-- **Math:** if there's enough memory and r can come out of m, then r is the one answer that m gives when there's always room

**English:** a function that uses `make` can end in more than one way, because memory can run out at any `make`. But if there was enough memory to begin with, only one answer can come out.

**Goal:** Lean's own functions never say that memory can run out. With this, a function that makes values can be read and proved like Lean's own, and the machine code still says what happens when
there's no room.

**If:**
- `c`: `r` can come out of the function, and an error only if there wasn't enough memory.
- `e`: there was enough.

**Proof:** a list of what can come out of a function. It says that each `make` gets its value, or the function goes on with the error. And it allows the error only if there wasn't enough memory.
- `Asks.Comes`: go through the function from the start to the end.
  Why: it does something, and at some point it's at a `make`, or it's done.
- `done`, `fail`: if it's done, there's one answer.
  Why: it's what the function says there, a value or an error of its own.
- `yes`: at a `make`, the value is there.
  Why: the other way is the error, and that one needs a proof that there wasn't enough memory. But there was. So the function goes on with the value, and that's a smaller piece of the same kind.

So there's only one way through. At each `make` only one way was left. So the answer is the one that you get if there's always room.

That's why you can read such a function as if memory never ran out, and still know what happens when it does. How much is enough stands in the claim for the machine code. That the code does ask only
for what it counted is the work of `compile_def`. -/
theorem Comes.sure {enough : Prop} {m : Asks bits β} {r : Except OutOfMemory β} (c : m.Comes enough r) (e : enough) : m.sure = some r := by
  induction c with
  | done | fail => rfl
  | yes _ ih => exact ih
  | no few => exact absurd e few

theorem Comes.always {enough : Prop} {p : β → Prop} {m : Asks bits β} {a : β} (c : m.Comes enough (.ok a)) (is : m.Always p) : p a := by
  generalize e : Except.ok a = r at c
  induction c with
  | done => cases e; exact is
  | fail => cases e
  | yes _ ih | no _ _ ih => exact ih (is _) e

/-- Whatever comes of `m'` comes of `m` too. -/
def Toward (enough : Prop) (m m' : Asks bits β) : Prop := ∀ r, m'.Comes enough r → m.Comes enough r

namespace Toward
variable {enough : Prop} {m : Asks bits β}
theorem here : Toward enough m m := fun _ c => c
theorem same {m' m'' : Asks bits β} (t : Toward enough m m') (e : m' = m'') : Toward enough m m'' := e ▸ t
/-- The value is there. -/
theorem yes {k : Bool → Asks bits β} (t : Toward enough m (.make k)) : Toward enough m (k true) := fun r c => t r (.yes c)
/-- There was no room for it. -/
theorem no {k : Bool → Asks bits β} (t : Toward enough m (.make k)) (few : ¬ enough) : Toward enough m (k false) := fun r c => t r (.no few c)
end Toward

/-- **English:** from `m` with the heap `h`, you can get to `m'` with the heap `h'`. Whatever comes of that comes of `m` too. -/
def Leads (all : Address bits → Prop) (m : Asks bits β) (h : Heap bits) (m' : Asks bits β) (h' : Heap bits) : Prop := ∀ r h'', m'.Goes all h' r h'' → m.Goes all h r h''

namespace Leads
theorem here {m : Asks bits β} {h : Heap bits} : m.Leads all h m h := fun _ _ g => g
theorem trans {m m' m'' : Asks bits β} {h h' h'' : Heap bits} (l : m.Leads all h m' h') (l' : m'.Leads all h' m'' h'') : m.Leads all h m'' h'' := fun r h₁ g => l r h₁ (l' r h₁ g)
theorem same {m m' : Asks bits β} {h : Heap bits} (e : m = m') : m.Leads all h m' h := e ▸ here
theorem ask {n : Nat} {k : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits β} {h : Heap bits} : (Asks.ask n k).Leads all h (k (h.new n).answer) (h.new n).heap := fun _ _ g => .ask g
/-- The heap answered, and it's known what. -/
theorem asked {n : Nat} {k : Except OutOfMemory {b : Buf bits // b.New n} → Asks bits β} {h : Heap bits} {y : WithHeap (Except OutOfMemory {b : Buf bits // b.New n}) bits} (e : h.new n = y) :
    (Asks.ask n k).Leads all h (k y.answer) y.heap := e ▸ ask
theorem back {b : Buf bits} {m : Asks bits β} {h : Heap bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) :
    (Asks.back b m).Leads all h m (h.after b) := fun _ _ g => .back apart keep (Heap.after_is apart keep ▸ g)
theorem forget {m : Asks bits β} {h : Heap bits} (b : Buf bits) (mine : ∀ a : Address bits, (Passed.memory b).Has a → all a) (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) :
    m.Leads all h m (h.after b) := fun _ _ g => .forget b mine apart keep (Heap.after_is apart keep ▸ g)
/-- Another function did its part. -/
theorem call {m : Asks bits β} {h : Heap bits} {y y' : WithHeap (Except OutOfMemory β) bits} (g : m.Goes all h y.answer y.heap) (e : y = y') : m.Leads all h (ofExcept y'.answer) y'.heap :=
  e ▸ fun _ _ g' => g.later g'
theorem bind {m m' : Asks bits α} {h h' : Heap bits} (f : α → Asks bits β) (l : m.Leads all h m' h') : (m.bind f).Leads all h (m'.bind f) h' := fun _ _ g =>
  let ⟨_, _, g₁, g₂⟩ := g.of_bind; (l _ _ g₁).bind g₂
theorem orElse {m m' : Asks bits β} {h h' : Heap bits} (f : OutOfMemory → Asks bits β) (l : m.Leads all h m' h') : (m.orElse f).Leads all h (m'.orElse f) h' := fun _ _ g =>
  let ⟨_, _, g₁, g₂⟩ := g.of_orElse; (l _ _ g₁).orElse g₂
theorem done {m : Asks bits β} {h h' : Heap bits} {a : β} (l : m.Leads all h (.done a) h') : m.Goes all h (.ok a) h' := l _ _ .done
theorem fail {m : Asks bits β} {h h' : Heap bits} {e : OutOfMemory} (l : m.Leads all h (.fail e) h') : m.Goes all h (.error e) h' := l _ _ .fail
end Leads

/-- **English:** the claim about a function in `New` that starts anywhere in its code. If it starts at the first byte, that's `Runs`. -/
structure _root_.LeanLean.RunsFrom (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : Compile.Entry) (x : α) (m : Asks bits β) (h : Heap bits)
    (stack : Nat := 0) : Prop where
  ends : ∃ (y : Except OutOfMemory β) (h' : Heap bits), m.Goes (Passed.memory (x, h)).Has h y h' ∧ Compile.ComesFrom T code (x, h) (WithHeap.mk y h') stack ∧ h'.head = h.head ∧
    ∀ a : Address bits, (Passed.memory x).Has a ∨ (Passed.memory h).Has a → (Passed.memory y).Has a ∨ (Passed.memory h').Has a

theorem _root_.LeanLean.RunsFrom.runs {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] {code : List Byte} {x : α} {m : Asks bits β} {h : Heap bits}
    {stack : Nat} (r : RunsFrom T code x m h stack) (alone : T.text = [])
    (accepted : ∀ y : WithHeap (Except OutOfMemory β) bits, T.accepts code (Passed.words bits (x, h)).length (Passed.words bits y).length) : Runs T code x m h stack :=
  let ⟨y, h', goes, comes, rest⟩ := r.ends
  ⟨y, h', goes, comes.returns alone (accepted _), rest⟩

/-- **English:** what the command proves about a function in `New`: the code works, and this is what comes of it. -/
structure Ends (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (bytes : Compile.Entry) (x : α) (m : Asks bits β) (h : Heap bits) (n : Nat)
    (y : WithHeap (Except OutOfMemory β) bits) : Prop where
  works : Compile.Works T bytes (x, h) y n False
  whole : Passed.whole bits y
  keeps : Compile.Keeps bits (x, h) y
  goes  : m.Goes (Passed.memory (x, h)).Has h y.answer y.heap
  head  : y.heap.head = h.head

namespace Ends
variable {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] {bytes : Compile.Entry} {x : α} {m : Asks bits β} {h : Heap bits} {n : Nat}

/-- One of the ways that it can end, if there is one. -/
noncomputable def pick (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (bytes : Compile.Entry) (x : α) (m : Asks bits β) (h : Heap bits) (n : Nat) :
    WithHeap (Except OutOfMemory β) bits := @Classical.epsilon _ ⟨⟨.error .outOfMemory, h⟩⟩ (Ends T bytes x m h n)

theorem picked (e : ∃ y, Ends T bytes x m h n y) : Ends T bytes x m h n (pick T bytes x m h n) := Classical.epsilon_spec_aux ⟨⟨.error .outOfMemory, h⟩⟩ _ e

theorem runs (e : ∃ y, Ends T bytes x m h n y) (fits : (Passed.words bits (x, h)).length ≤ T.argument.length) (small : n < 2 ^ 31)
    (whole : Passed.whole bits (x, h)) : RunsFrom T bytes x m h n := by
  obtain ⟨y, e⟩ := e
  exact ⟨y.answer, y.heap, e.goes, ⟨e.works, fits, small, whole, e.whole⟩, e.head, fun a ha => (Piece.has_join a).1 (e.keeps a ((Piece.has_join a).2 ha))⟩

end Ends
end Asks

namespace RunsFrom
variable {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] {code : Compile.Entry} {x : α} {m : Asks bits β} {h : Heap bits} {stack : Nat}

/-- `Runs.Is`, for a function that starts anywhere in its code. -/
structure Is (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : Compile.Entry) (x : α) (m : Asks bits β) (h : Heap bits) (stack : Nat)
    (y : WithHeap (Except OutOfMemory β) bits) : Prop where
  goes  : m.Goes (Passed.memory (x, h)).Has h y.answer y.heap
  comes : Compile.ComesFrom T code (x, h) y stack
  head  : y.heap.head = h.head
  keeps : Compile.Keeps bits (x, h) y

/-- What came of it. -/
noncomputable def result (T : Target bits) {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] (code : Compile.Entry) (x : α) (m : Asks bits β) (h : Heap bits) (stack : Nat) :
    WithHeap (Except OutOfMemory β) bits := @Classical.epsilon _ ⟨⟨.error .outOfMemory, h⟩⟩ (Is T code x m h stack)

theorem is (r : RunsFrom T code x m h stack) : Is T code x m h stack (result T code x m h stack) :=
  let ⟨a, h', goes, comes, head, keeps⟩ := r.ends
  Classical.epsilon_spec_aux ⟨⟨.error .outOfMemory, h⟩⟩ _ ⟨⟨a, h'⟩, goes, comes, head, fun x hx => (Piece.has_join x).2 (keeps x ((Piece.has_join x).1 hx))⟩

theorem goes (r : RunsFrom T code x m h stack) : m.Goes (Passed.memory (x, h)).Has h (result T code x m h stack).answer (result T code x m h stack).heap := r.is.goes
theorem comes (r : RunsFrom T code x m h stack) : Compile.ComesFrom T code (x, h) (result T code x m h stack) stack := r.is.comes
theorem head (r : RunsFrom T code x m h stack) : (result T code x m h stack).heap.head = h.head := r.is.head
theorem keeps (r : RunsFrom T code x m h stack) : Compile.Keeps bits (x, h) (result T code x m h stack) := r.is.keeps
end RunsFrom


theorem Heap.new_head (h : Heap bits) (n : Nat) : (h.new n).heap.head = h.head := (h.new_right n).1

theorem Heap.after_returns {T : Target bits} {code : List Byte} {stack : Nat} {h : Heap bits} {b : Buf bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b))
    (keep : Heap.Keepable b.address b.size) (r : Returns T code (h, b) (h.back b apart keep) stack) : Returns T code (h, b) (h.after b) stack := after_is apart keep ▸ r
/-- The same for a function that starts somewhere inside of the code. -/
theorem Heap.after_comes {T : Target bits} {code : Compile.Entry} {stack : Nat} {h : Heap bits} {b : Buf bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b))
    (keep : Heap.Keepable b.address b.size) (r : Compile.ComesFrom T code (h, b) (h.back b apart keep) stack) : Compile.ComesFrom T code (h, b) (h.after b) stack := after_is apart keep ▸ r
theorem Heap.after_keeps {h : Heap bits} {b : Buf bits} (apart : (Passed.memory h : Piece bits).Apart (Passed.memory b)) (keep : Heap.Keepable b.address b.size) :
    Compile.Keeps bits (h, b) (h.after b) := after_is apart keep ▸ fun a ha => ((h.back_right b apart keep).2 a).2 ((Piece.has_join a).1 ha)

/-- **Math:** if the code Runs for x with m, and p holds for each answer that m can give, then the code comes back with some y, and p(y) holds unless y is an error

**English:** if you prove in Lean that a function always gives a good answer, then its machine code does too. The other thing that can come out is the error that there's no room.

**Goal:** people prove things about Lean's functions in Lean. This carries what they proved over to the machine code, also for functions that ask for memory.

**If:**
- `inst`: the answer can say that there was no room.
- `r`: the code does what the function `m` says, with the heap `h`.
- `is`: you proved that every answer of the function is good.

**Proof:** the claim `Runs` for the machine code, from `compile_def`. And your own proof about the function. In that one you may know nothing about the heap, only that a new block is full of zeros and
has the size that you asked for.
- `y, h', goes, returns`: the claim says how the run went, in Lean.
  Why: it gives an answer and a heap, and says two things. The machine code comes back with exactly those. And the function can really end like that, if each time it asks, it gets what the heap has at
  that moment.
- `part 2`: at the end, there's your answer, and it's good.
  Why: that's what your proof says at that place. If the function ends with the error, there's nothing to show.
- `Asks.Goes.always`: follow that way from the start to the end.
  Why: each time the function asks for memory, your proof covers whatever comes back. So it covers what the heap gave. Giving a block back doesn't change what the answer will be. Nor does a block that
  the function simply forgot about.

So you can prove things about the Lean function and never think about machine code or the heap. The error can't come without a reason either: the heap says no only if there's no room, and that's
proved under The heap. -/
theorem Runs.always {T : Target bits} {α β : Type} [Passed α bits] [Passed β bits] [CanFail β] [CanFail.Tells β bits] {code : List Byte} {x : α} {m : Asks bits β} {h : Heap bits} {stack : Nat} (r : Runs T code x m h stack) {p : β → Prop} (is : m.Always p) :
    ∃ (y : Except OutOfMemory β) (h' : Heap bits), Returns T code (x, h) (WithHeap.mk y h') stack ∧ ∀ a, y = .ok a → p a :=
  let ⟨y, h', goes, returns, _⟩ := r.ends
  ⟨y, h', returns, fun _ e => (e ▸ goes).always is⟩

end LeanLean
