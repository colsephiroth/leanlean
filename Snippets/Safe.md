# Layer 4: Safe

*A chapter of the design. [README.md](../README.md#the-layers) has the others.*

## What Safe means

```lean
def may (own lent : Address bits → Prop) : Address bits → Prop := fun a => own a ∨ lent a

structure Safe (h : Hardware bits Event) (handed lent later : Address bits → Prop) (done : h.S → Prop) (start : h.S)
    (own : h.S → Address bits → Prop) : Prop where
  begins  : ∀ a, own start a → handed a
  goesOn  : ∀ s, h.Reaches start s → done s ∨ (h.step s).isSome
  alone   : ∀ s, h.Reaches start s → ∀ s', h.LooksSame (may (own s) lent) s s' → h.LeavesAlone (own s) s'
  blind   : ∀ s, h.Reaches start s → h.LooksOnlyAt (may (own s) lent) s
  inside  : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.gaveAway es a → own s a
  honest  : ∀ s t es, h.Reaches start s → h.step s = some (t, es) →
    ∀ a, own t a → (own s a ∧ ¬ h.gaveAway es a) ∨ h.given es a
  allowed : ∀ s t es, h.Reaches start s → h.step s = some (t, es) → ∀ a, h.given es a → later a
```

- **Math:** own(start) ⊆ handed. For every state s that start can reach: s is a proper end or has a next step, writes(s) ⊆ own(s), and reads(s) ⊆ own(s) ∪ lent. If s steps to t, then own(t) ⊆ (own(s) minus what it gave away) ∪ what it was given, what it gave away is in own(s), and what it was given is in later.
- **English:** the program writes only to what's its own, looks only at that and at what it was lent, and never does something that has no meaning. It can't give away what it doesn't own, and it can't claim to own something that nobody gave it. `later` is what it may be handed while it runs, which is usually nothing. A program's own code is lent to it, so it can't change it.

What that gets you, proved for every safe program, whatever its proof claims that it owns:

```lean
theorem Safe.never_damages (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s) (a : Address bits)
    (now : ¬ handed a) (ever : ¬ later a) : s.2 a = start.2 a

theorem Safe.never_writes (safe : Safe h handed lent later done start own) {s : h.S} (hs : h.Reaches start s)
    (goes : (h.step s).isSome) (a : Address bits) (writes : h.writes s a) : handed a ∨ later a

theorem Safe.never_tells (safe : Safe h handed lent nothing done start own) {s : h.S} (hs : h.Reaches start s) (start' : h.S)
    (same : h.LooksSame (may handed lent) start start') :
    ∃ s', h.Reaches start' s' ∧ s'.1 = s.1 ∧ (h.step s').map (·.2) = (h.step s).map (·.2)
```

- **Math:** for every state s it can reach, mem(s)(a) = mem(start)(a) for every a ∉ handed ∪ later, and writes(s) ⊆ handed ∪ later. If later = ∅ and start′ differs from start only outside handed ∪ lent, then start′ can reach an s′ with the same core as s, and the next step of both shows the same events.
- **English:** memory that nobody handed it stays as it was, however long it runs. That includes what it was only lent. It never even writes back the byte that was already there. And if you change memory that nobody handed or lent it, it still does the same, so it can't tell anyone what was in there.

Whoever claims that a program is safe also picks `done`, what counts as finished. If every state counts, "never gets stuck" means nothing, so read `done` in every claim. For compiled functions it isn't a choice: finished means back at whoever called.

Safe means no damage. A program that hangs is still safe, because servers are meant to run forever. Lean already asks normal functions to finish, and marks the ones that might not with `partial`. Safe doesn't say that the answer is right either. Both are extra promises you can add to a function.

## Sharing memory

"One writer or any number of readers" is proved, not assumed:

```lean
theorem side_by_side {h : ι → Hardware bits Event} {handed lent : ι → Address bits → Prop} {done : (i : ι) → (h i).S → Prop}
    {start : ((i : ι) → (h i).Core) × Mem bits} {own : (i : ι) → (h i).S → Address bits → Prop}
    (safe : ∀ i, Safe (h i) (handed i) (lent i) nothing (done i) (start.1 i, start.2) (own i))
    (rule : ∀ i j, i ≠ j → ∀ a, handed i a → ¬ handed j a ∧ ¬ lent j a)
    {now : ((i : ι) → (h i).Core) × Mem bits} (run : Together h start now) (i : ι) :
    ∃ m, (h i).Reaches (start.1 i, start.2) (now.1 i, m) ∧
      (h i).LooksSame (may (own i (now.1 i, m)) (lent i)) (now.1 i, m) (now.1 i, now.2)
```

- **Math:** let handedᵢ ∩ (handedⱼ ∪ lentⱼ) = ∅ for all i ≠ j. If the programs together reach (c, m), then each i alone reaches (cᵢ, mᵢ), and mᵢ agrees with m on everything i may look at.
- **English:** start any number of safe programs in one memory and let them take turns in any order. If nobody was handed what someone else owns or was lent, each one runs as if it were alone.

## Two ways to be safe

- **The easy way:** simple rules that Lean checks by itself, like Rust's. Most code never needs more.
- **The open way:** when the simple rules say no, you prove it yourself with permissions. Whoever uses your piece sees no difference.

The easy way is built out of the open one, so its rules can be proved and not trusted. One isn't proved yet: the use-it-once check. That's what makes this a limitless Rust: the limit is what's true, not what a fixed checker understands.

## Memory you own

```lean
def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

def bad (b : Buf) (h : 0 < b.size) : Buf × Buf := (b.set 0 7, b)
-- error: `b` is used twice.
-- It was already used up on this line. There's only one: a `Buf` may not be copied.
```

- **Math:** for |b| > 0, good(b) = b\[0 ↦ 7\] and bad(b) = (b\[0 ↦ 7\], b)
- **English:** `good` changes the first item where it sits. `bad` wants the changed block and the original, but there's only one block, so it doesn't build. If you want a copy, you ask for one.

`Buf` alone is a block with 64-bit addresses. A function for blocks on any computer says `Buf bits`, and nothing else about it changes:

```lean
def mark {bits : Nat} (b : Buf bits) (h : 0 < b.size) : Buf bits := b.set 0 7
```

- **Math:** for every n and every block b of Mem(n) with |b| > 0, mark(b) = b\[0 ↦ 7\]
- **English:** `compile_def` takes the size from the computer that it makes code for. On x86-64, `mark` and `good` have the same machine code.

Normal Lean values keep working as they do now. Lean cleans up behind them and copies when it has to. Owning memory is for when you want control.

## How often something may be used

Every type answers two questions: may you copy it, and may you forget it?

```lean
class NoCopy (α : Type)

class NoDrop (α : Type)
```

- **Math:** normally α has a map α → α × α that sends a to (a, a), and a map α → 1. NoCopy(α) takes away the first, and NoDrop(α) the second. A type can have both marks, one or neither.
- **English:** anything may be copied and forgotten unless its type says no. That way today's Lean types need no marks at all.

| | May forget it | Must use it |
| --- | --- | --- |
| **May copy it** | Normal: any number of times. All of today's Lean | Relevant: at least once |
| **May not copy it** | Affine: at most once. `Buf` | Linear: exactly once. A change you must save or throw away |

The related ideas come out of the same two switches:

- **Unique:** nobody else has this. It's true of anything that may not be copied, so it can be changed in place. For normal values, Lean already checks it while the program runs.
- **Zero uses:** it's only there for the proof and is gone when the program runs. Lean already does this for proofs, and for the value inside a permission.
- **Ordered:** exactly once, in a fixed order. It can be built on top of linear: each permission says which one comes next.

## The use-it-once check

Lean runs this check by itself on every new function in a file that imports LeanLean. It's what refuses `bad`, at the second `b`. It also works out what a general function asks of its items, and nobody has to write that down:

```lean
#needs List.reverse     -- works for anything.
#needs List.head?       -- works if α may be forgotten.
#needs List.replicate   -- works if α may be copied and forgotten.
```

- **Math:** reverse needs neither map. head? needs α → 1, because it drops the rest of the list. replicate needs both α → α × α and α → 1, because a list of length 0 forgets the value.
- **English:** Lean's own functions work on memory you own, wherever they can. About half of the functions in Lean's `List` never copy an item, so those work for a list of blocks.

Something that you must use can also get lost because a function stops early. In a `do` block, one line can end the whole block, and what comes after it doesn't run then. In `New`, that's every line that asks for memory. So the check looks at that way out too:

```lean
def slow (c : Change) : New String := do
  let ⟨_b, _⟩ ← Buf.new 16
  return c.save
-- error: `c` gets lost if `Buf.new 16` fails.

def saveFirst (c : Change) : New String := do
  let text := c.save
  let ⟨_b, _⟩ ← Buf.new 16
  return text

def saveOrUndo (c : Change) : New String := do
  match ← observing (Buf.new 16) with
  | .ok ⟨_b, _⟩ => return c.save
  | .error e => c.undo; throw e
```

- **Math:** if there's a block of 16 boxes, slow(c) = saveFirst(c) = saveOrUndo(c) = save(c). Otherwise all three are the error. slow(c) then has nothing in it that comes from c, saveFirst(c) worked out save(c) before that, and saveOrUndo(c) did undo(c).
- **English:** `slow` could end with a change that nobody saved or threw away. `saveFirst` saves it before anything can go wrong. `saveOrUndo` looks at the error first, and says what happens to the change in both cases.

It's the same in `Option`, `Except` and `IO`, for a `throw`, and for a loop that can stop. `a && b` and `x.getD b` may not work out `b` either. The check follows this through your own functions and finds out which lines can't fail, like `b.free`, or one with a `catch` around it. What comes after those is fine.

What you hand to a function counts as used, also if that function ends with an error. Not losing it is up to that function, and the check has looked at it where it was written. The exception is a function that isn't written in Lean: nobody checks what that one does with it.

The check isn't proved. It's there for early, readable errors. The compiler keeps its own account of permissions, which is proved, so it refuses bad and made-up permissions without asking the check. The check also stops someone from making up a permission, which Lean's `private` alone doesn't. It sees functions that are written in a file. A program that adds functions to Lean behind its back gets past it, but not past the compiler.

## When something goes wrong

Lean has three ways to take an item out of an array: `xs[i]` needs a proof that `i` isn't too big, `xs[i]?` gives back `some x` or `none`, and `xs[i]!` panics if `i` is too big.

```lean
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]? = some xs[i] ∧ xs[i]! = xs[i] := by simp [h]

example (xs : Array Nat) (i : Nat) (h : ¬ i < xs.size) : xs[i]? = none ∧ xs[i]! = default := by simp [h]
```

- **Math:** with n = |xs|: `xs[i]` is xᵢ and exists only for i < n. `xs[i]?` is xᵢ if i < n, otherwise none. `xs[i]!` is xᵢ if i < n, otherwise a default value.
- **English:** prove it's there, ask if it's there, or hope it's there.

What can fail says so in its type, as in Lean today. That includes asking for memory you own. `xs[i]!` stays, because old programs use it. But a proof about a function that uses it doesn't tell you that there's a default in there, so you get a warning:

```lean
def weekday (names : Array String) (day : Nat) : String := names[day]!
-- If there's nothing there, `names[day]!` quietly carries on with a default value.

def greeting (names : Array String) (day : Nat) : String := "Happy " ++ weekday names day
-- `weekday` can quietly carry on with a default value. It uses `xs[i]!`.
```

- **Math:** weekday(names, d) is names_d if d < |names|, and otherwise "". So greeting(names, d) = "Happy " for every d ≥ |names|.
- **English:** if there's no such day, nothing stops. The greeting just has no name in it. The first warning is about the spot itself, and the second one is about a function that you call.

The same goes for math that has no answer. On natural numbers, `3 - 5` is 0 in Lean, and so is `7 / 0`. Nearly every `-` in a program is fine, so there's only a warning if Lean can't rule the odd case out:

```lean
def moneyBack (paid price : Nat) : Nat := paid - price
-- If `paid` is smaller than `price`, `paid - price` quietly gives 0. Lean can't rule that out here.

def moneyBack? (paid price : Nat) : Option Nat := if price ≤ paid then some (paid - price) else none
```

- **Math:** moneyBack(a, b) = max(a - b, 0). moneyBack?(a, b) is a - b if b ≤ a, and otherwise none.
- **English:** if you pay too little, `moneyBack` says that you get 0 back. `moneyBack?` says that something is wrong. Lean sees the `if`, so it knows that the `-` in there is fine.

It's an ordinary Lean lint, so nothing stops building because of it, unless you ask for that. It says what to use instead. If the function could ask for something that rules it out, it writes that down too, ready to paste: `(_ : price ≤ paid := by known)`. The [next part](#rules-for-values) is about those. This is what it knows:

| What | Example | When there's a warning |
| --- | --- | --- |
| Everything in Lean's library that uses a default and has a `!` at the end, and `panic!`, `unreachable!` and `assert!` | `xs[i]!` | always, and also in the functions that call yours, however deep |
| A letter or a digit that nobody picked | `"".front` is `'A'` | the same |
| Natural numbers that stop at 0 | `3 - 5`, `Nat.pred 0`, `Int.toNat (-3)` | if Lean can't rule it out |
| Math that has no answer | `7 / 0`, `7 % 0`, `Nat.log2 0` | if Lean can't rule it out |
| A search that finds nothing and still gives a number or a place | `[1, 2].idxOf 9` is 2, and `"ab".find 'x'` is the end of the text | if Lean can't rule it out and nobody checks the answer |
| A plain `+`, `-`, `*` or `-x` on numbers with a fixed size | `200 + 100` is 44 in a `UInt8` | if Lean can't show that the answer fits |
| Making such a number from a bigger one | `Nat.toUInt8 300` is 44 | the same |
| Moving the bits of such a number too far, with `<<<` or `>>>` | `x >>> 70` is `x >>> 6` for a `UInt64` | if Lean can't show that there are that many places. For a number that's written there, like 70, it knows |
| A change to a list that does nothing | `[1, 2].set 9 0` is `[1, 2]`, and `[].tail` is `[]` | if Lean can't show that the place is there |
| A list that ends too early | `[1, 2].zip [3]` is `[(1, 3)]`, and `[1, 2].take 9` is `[1, 2]` | if Lean can't show that there's enough |

The compiler doesn't go by any of this. It takes [every one of these](Compiler.md#when-something-is-missing) and gives the same answer as Lean. So the lint is the only place that decides what a project allows. If a function comes from a file without this lint, or from another package, there's one more warning at its `compile_def`, because nobody got one before.

To rule something out, Lean goes by what's known at that spot: what the function asks for, an `if` or a `match` around it, an early `return` or `throw`, where a loop starts and ends, a `have` above it, and the rules that values have in their types. It gets a little time for that. So a warning doesn't mean that something is wrong, only that nobody has shown that it's right.

After a search, people often look at the answer first and check it then, like in `if i < xs.length`. So that counts too, as long as it really tells apart if something was found.

| To get this | Write this in a file | Or in `lakefile.toml`, under `[leanOptions]` |
| --- | --- | --- |
| Only your own code. That's the normal setting | | |
| Everything, so also inside other packages and Lean's own library | `set_option linter.panic.everything true` | `weak.linter.panic.everything = true` |
| No warnings | `set_option linter.panic false` | `weak.linter.panic = false` |
| The strict mode: each of these warnings is an error | `set_option linter.panic.strict true` | `weak.linter.panic.strict = true` |

With `in` behind it, a line like that is only for the next function. If you switch the warning off for a function, that means it's fine, so whoever calls it doesn't get one either.

Your own code is whatever is in the same package. A function from somewhere else is trusted unless its name ends in `!`, which is how Lean marks the ones that do this, or it's one of the 13 that give a letter or a digit that nobody picked. For everything that Lean tries to rule out, only the function that it's written in gets a warning. Many others have a `!` somewhere inside, for something that can't happen. We tried it on Lake, the build tool that comes with Lean, which has about 3,700 functions. The normal setting has a warning for 10% of them: 2% have such a spot, and the rest call one of those. Only 35 functions get one for something that Lean couldn't rule out, and in all of Lean it's 3% of 43,000. With everything, it's 41%. The extra ones that we looked at were nearly all for something that can't happen.

What gets through:

- a few that are the point, or that nearly everybody means: a `BitVec` and a `Fin`, which are made for wrapping around, bits that fall out with `<<<`, powers, and pieces of a text. On a `BitVec`, `x >>> 70` is right as it is: every bit is gone, so it's 0
- the same bits read with a sign and without one: `(-1 : Int64).toUInt64` is 18446744073709551615, and `(200 : UInt8).toInt8` is -56
- the smallest number with a sign, which has nothing on the other side of 0: `(-128 : Int8) / -1` and `(-128 : Int8).abs` are both -128
- math that somebody else's function does, or that's called by its name and not written as `+`: `[200, 100].sum` is 44 for `UInt8`, and so is `(200 : UInt8).add 100`. Only `shiftLeft` and `shiftRight` count by name too
- pieces of an array that stop at its end, like `xs[2:10]`, and `splitAt` for a list
- what doesn't fit when it comes from a letter or a `Float`: `'Ā'.toUInt8` is 0, and a `Float` of 10³⁰ becomes 255
- everything that Lean tries to rule out, if it's in a function from another package, with either setting
- a search whose answer gets checked, but then used anyway
- a function that isn't written in Lean and doesn't come with Lean
- a `!` in what a theorem says, because that doesn't run
- in the normal setting, a function from another package that does this and doesn't have a `!` in its name

Our own code is in the strict mode too: everything that our claims are built from, the heap, and all the examples. The files that only write proofs switch it off, because a wrong default there can only end in an error: Lean checks every proof that comes out. That isn't enough for a definition that a claim is built from. If a default hides in there, the claim says less than it seems to, and its proof still checks. So a test goes through all of those, and also through what they only say and never run. If Lean can't rule out a made-up answer somewhere, a line above has to say why it's fine. On an Arm chip, for example, dividing by 0 really does give 0.

## Rules for values

A type says what kind of thing something is. A rule says more: this price is at most what was paid, or this number is at most 100. Other languages call that a refinement type. Lean has two ways to write a rule already:

```lean
def exactChange (paid price : Nat) (_ : price ≤ paid := by known) : Nat := paid - price

abbrev Percent := {n : Nat // n ≤ 100}

def discount (price : Nat) (off : Percent) (_ : price < 10000 := by known) : Nat := price * off / 100
```

- **Math:** exactChange(a, b) = a - b, given b ≤ a. Percent = {n ∈ ℕ | n ≤ 100}. discount(a, p) = ⌊a · p / 100⌋, given a < 10000 and p ∈ Percent.
- **English:** next to the value, the price stays a plain number. In the type, the rule gets a name, and you can use it again. Either way, the function can rely on it: `paid - price` never stops at 0.

What Lean doesn't have is an easy way to get the proof. That's what `known` is for: it looks for one in what's known at that spot. Lean's `if _ : … then … else …` keeps what it found out, so with one of those around the call, `known` finds the rest:

```lean
def refund (paid price : Nat) : Option Nat := if _ : price ≤ paid then some (exactChange paid price) else none

#eval discount 50 ⟨20, by known⟩   -- 10
#eval exactChange 3 5   -- error: Lean can't show this here: 5 ≤ 3
```

- **Math:** refund(a, b) = a - b if b ≤ a, and otherwise none. discount(50, 20) = 10, and exactChange(3, 5) doesn't exist, because 5 > 3.
- **English:** a wrong value is an error before the program runs. If nobody checked, that's an error too, and it says what's missing.

Here's what `known` can use: what the function itself asks for, an `if _ : …` around the call, a `have` before it, and the rules that values have in their types. It tries Lean's `omega`, `grind` and `decide`, for a short time. If you have a proof yourself, hand it over: `exactChange a b h`, or `⟨n, h⟩` for a `Percent`.

A rule costs nothing. It's only there for the proofs, so it's gone in the machine code, on x86-64 and on Arm. The compiler uses it too: that's how it knows that `price * off` fits in a register.

Good to know:

- **A number for a `Percent`** is always `⟨n, by known⟩`. That's the same for what a function gets, for an answer and in a list.
- **The `_ :` matters.** Without it, Lean forgets what the `if` found out.
- **After an early `return` or `throw`,** Lean only knows what the `if` found out if there's an `else`. So write `if _ : paid < price then return 0 else`, and go on with the next line. It doesn't have to move to the right.
- **To compare a `Percent`,** write `off.1 < 50`. The `.1` is the plain number.
- **After a `match`,** Lean only knows the answer if you give it a name: `match h : x with`.
- **Not yet:** a compiled function that makes a list or a tree can't ask for a rule next to a value itself. What it uses can.

## No made-up answers

Lean gives an answer to everything, also where there isn't a right one. Sometimes that's just what you want: a hash is supposed to wrap around. Then the name should say so, and there are names for that:

```lean
example (x y : UInt64) : (x.wrappingAdd y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := x.toNat_wrappingAdd y

example (x y : UInt64) : (x.saturatingAdd y).toNat = min (x.toNat + y.toNat) (2 ^ 64 - 1) := x.toNat_saturatingAdd y

example (x y z : UInt64) : x.checkedAdd y = some z ↔ x.toNat + y.toNat = z.toNat := x.checkedAdd_iff y z
```

- **Math:** wrappingAdd(x, y) = (x + y) mod 2⁶⁴ and saturatingAdd(x, y) = min(x + y, 2⁶⁴ - 1). checkedAdd(x, y) is x + y if that's below 2⁶⁴, and otherwise none.
- **English:** start again at 0, stop at the biggest number, or say that it doesn't fit. The last line says all there is to say about a checked one: if it gives an answer, that's the right one, and if there's a right one, it gives it.

They're ordinary functions in `LeanLean/Lint/Named.lean`, each with such a theorem behind it:

| Names | For | What happens if there's no right answer |
| --- | --- | --- |
| `wrappingAdd`, `wrappingSub`, `wrappingMul`, `wrappingNeg` | `UInt8` to `UInt64`, `Int8` to `Int64`, `USize` and `ISize` | it goes on at the other end |
| `saturatingAdd`, `saturatingSub`, `saturatingMul` | the same, and `saturatingSub` for a `Nat` | it stops at the biggest or the smallest number |
| `checkedAdd`, `checkedSub`, `checkedMul`, `checkedDiv`, `checkedMod` | the same, but the last two only from 0 on. For a `Nat`, `checkedSub`, `checkedDiv` and `checkedMod` | `none` |
| `wrappingShiftLeft`, `wrappingShiftRight` | all of those again | after the last place, it starts again at 0 |
| `checkedShiftLeft`, `checkedShiftRight` | the same | `none` if there aren't that many places |
| `ofNatWrapping`, `ofIntWrapping`, `ofNat?`, `ofInt?`, and Lean's own `ofNatClamp`, `ofIntClamp` and `Int.toNat?` | making one of those numbers from a `Nat` or an `Int` | it wraps, it's `none`, or it stops |
| `toUInt8Wrapping` and the like | making one from a bigger one of the same kind | only the lowest bits stay |
| `setIfInBounds`, `modifyIfInBounds`, `eraseIdxIfInBounds`, `insertIdxIfInBounds` | `List`. Lean has most of these for `Array` | nothing changes |
| `tailIfAny` and `dropLastIfAny`, and `popIfAny` | `List`, and `Array` | an empty one stays empty |
| `zipShortest`, `zipWithShortest`, `takeAtMost`, `dropAtMost`, and `extractAtMost` | `List` and `Array`, and the last one only `Array` | it stops where the list ends |

A wrapping one costs nothing. The tests check that `x.wrappingAdd y` and `x + y` become the same bytes. In a proof, `simp` and `grind` turn it back into the plain one, so everything that Lean knows about `+` still works.

A plain `+` is for when the answer fits. If Lean can't tell that it does, you get a warning:

```lean
def withTip (price tip : UInt8) : UInt8 := price + tip
-- If `price + tip` doesn't fit in a `UInt8`, it quietly goes on at the other end. Lean can't rule that out here.

def withSmallTip (price tip : UInt8) (_ : price.toNat + tip.toNat < 2 ^ 8 := by known) : UInt8 := price + tip
```

- **Math:** withTip(p, t) = (p + t) mod 2⁸. withSmallTip(p, t) is there only if p + t < 2⁸, and then it's p + t.
- **English:** a price of 200 and a tip of 100 make 44. The second one has a [rule](#rules-for-values) that this can't happen, so its `+` is fine. The warning writes out that rule, ready to paste. An `if` in the function would do as well.

Moving bits has the same trap:

```lean
example (x : UInt64) : x >>> 70 = x >>> 6 := rfl

def tooFar (x : UInt64) : UInt64 := x >>> 70
-- `x >>> 70` quietly moves the bits by 6, because a `UInt64` has only 64 of them.

example (x y : UInt64) : (x.wrappingShiftRight y).toNat = x.toNat / 2 ^ (y.toNat % 64) := x.toNat_wrappingShiftRight y
```

- **Math:** tooFar(x) = ⌊x / 2⁶⌋, and not ⌊x / 2⁷⁰⌋ = 0. wrappingShiftRight(x, y) = ⌊x / 2^(y mod 64)⌋.
- **English:** after 63 places, it starts again at 0. The chip does that too, so it's fast, and `wrappingShiftRight` is for when you want it. `x >>> (n % 64)` gets no warning, because Lean sees that it can't go too far.

This changes nothing about what a program does, and in other people's code it's never more than a warning. If you want to be sure, there's the strict mode. Then code with a made-up answer doesn't build, unless a name says so:

```lean
set_option linter.panic.strict true in def plainDouble (x : UInt64) : UInt64 := x + x
-- error: If `x + x` doesn't fit in a `UInt64`, it quietly goes on at the other end. Lean can't rule that out here.
```

- **Math:** plainDouble(x) = 2x mod 2⁶⁴, and that's only 2x for x < 2⁶³.
- **English:** say `x.wrappingAdd x` if it's supposed to wrap around, or say why it fits. Without `in`, that line is for the rest of the file, and in `lakefile.toml` it's for a whole project.

## Still open

- **Where the use-it-once check is too strict.** It refuses Lean's own `for` over a list of blocks, taking one item out of an array with `xs[i]`, and code that works for any monad. Lending doesn't settle these, because it only covers a function's arguments. It also refuses something that you must use in both halves of a `try … catch`, where only one of them gets to use it.
- **Memory that goes back and forth.** A program that may be handed memory while it runs can claim it got some back when it didn't. `Tests/Gaps.lean` shows it. Closing that takes a rule about two programs together.
- **Lending to another program that's running.** A function can lend a block for a call, but lending between programs that run at the same time still needs rules. [The sharing proof](#sharing-memory) is about programs that take turns one step at a time, and real cores are looser about the order in which others see their writes. That can't matter while nobody looks at what somebody else writes, but the last step of that argument isn't proved. How several threads take turns with one permission is on the board, as "Locks".
