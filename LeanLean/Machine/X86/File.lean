import LeanLean.Machine.X86.Linux

/-! # Layer 3: how Linux starts a program from a file

A program file isn't only instructions. In front it says which bytes go where in memory, and where to begin. Linux reads that, and the format is called ELF.

`loads` says what Linux makes of a file, for the few kinds of files that we need. That's trusted. It's written after `elf(5)`, `execve(2)` and the System V ABI, and
`scripts/chips/compare_linux.py` asks Linux itself, and `readelf`, if they see our files the same way.

`file` makes such a file. That isn't trusted: `loads_file` proves that Linux gets out of it what went in. -/

namespace LeanLean.X86

/-- A number as `k` bytes, lowest first.

**Math:** ⌊n / 256ⁱ⌋ mod 256 for i from 0 to k - 1 -/
def little (k n : Nat) : List Byte := (List.range k).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- And back again.

**Math:** Σ bᵢ · 256ⁱ -/
def number (bs : List Byte) : Nat := bs.foldr (fun b n => b.toNat + 256 * n) 0

theorem number_little (k n : Nat) (h : n < 256 ^ k) : number (little k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero, Nat.lt_one_iff] at h; subst h; rfl
  | succ k ih =>
    have e : little (k + 1) n = BitVec.ofNat 8 n :: little k (n / 256) := by
      simp only [little, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
      congr 1
      exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [e, number, List.foldr_cons, ← number, ih _ (by rw [Nat.pow_succ'] at h; exact Nat.div_lt_of_lt_mul h), BitVec.toNat_ofNat]
    omega

/-- Some bytes that are in memory when a program starts.

**English:**
- `place`: the address of the first one.
- `bytes`: what's there.
- `mayWrite`: the program may change them, and may not run them. If this is off, it's the other way around. It may look at them either way. -/
structure Part where
  place    : Word
  bytes    : List Byte
  mayWrite : Bool
  deriving DecidableEq

/-- A program that's ready to start: what goes into memory, and the address of the first instruction. -/
structure Image where
  entry : Word
  parts : List Part
  deriving DecidableEq

-- `loads` makes sure that the file goes that far.
set_option linter.panic false in
/-- The number that's in these `k` bytes of a file, from byte `i` on. -/
def field (f : List Byte) (i k : Nat) : Nat := number ((f.drop i).take k)

/-- Linux sets up memory one page at a time. This is the size of one. -/
def page : Nat := 4096

-- A page is never 0 bytes long.
set_option linter.panic false in
/-- **English:** one entry of the list in front: 56 bytes that say where some of the file goes. Three kinds have a meaning here, and any other gives `none`:

- Type 1 with the rights 5, to look and to run: a piece of the file goes to that address, just as it is. How far it is into a page has to be the same in the file and in memory.
- Type 1 with the rights 6, to look and to write: that many boxes from that address on, with zeros in them. It starts with a page, and takes nothing from the file.
- Type 0x6474e551: this is about the stack that Linux makes, and says that nobody may run what's on it. Our programs don't use that stack. -/
def entryAt (f : List Byte) (i : Nat) : Option (List Part) :=
  let kind := field f i 4
  let rights := field f (i + 4) 4
  let offset := field f (i + 8) 8
  let place := field f (i + 16) 8
  let inFile := field f (i + 32) 8
  let inMemory := field f (i + 40) 8
  if kind = 1 ∧ rights = 5 ∧ offset % page = place % page ∧ offset + inFile ≤ f.length ∧ inMemory = inFile then
    some [⟨BitVec.ofNat 64 place, (f.drop offset).take inFile, false⟩]
  else if kind = 1 ∧ rights = 6 ∧ place % page = 0 ∧ inFile = 0 then
    some [⟨BitVec.ofNat 64 place, List.replicate inMemory 0, true⟩]
  else if kind = 0x6474e551 ∧ rights = 6 then some []
  else none

-- A page is never 0 bytes long.
set_option linter.panic false in
/-- **Math:** the parts are at p₁ < p₂ < …, none is empty, no page has boxes of two of them, and all of them are between 2¹⁶ and 2³²

**English:** there's nothing in their way. Linux keeps the lowest addresses free, and puts its own things far above. Two parts can't be in one page, because a page has the same rights
everywhere. -/
def Clear (from_ : Nat) : List Part → Prop
  | [] => from_ ≤ 2 ^ 32
  | p :: ps => from_ ≤ p.place.toNat / page * page ∧ p.bytes ≠ [] ∧ Clear (p.place.toNat + p.bytes.length) ps

-- A page is never 0 bytes long.
set_option linter.panic false in
instance decideClear : (n : Nat) → (ps : List Part) → Decidable (Clear n ps)
  | n, [] => inferInstanceAs (Decidable (n ≤ 2 ^ 32))
  | n, p :: ps => have := decideClear (p.place.toNat + p.bytes.length) ps; inferInstanceAs (Decidable (n ≤ p.place.toNat / page * page ∧ p.bytes ≠ [] ∧ Clear (p.place.toNat + p.bytes.length) ps))

-- If there are fewer than 7 bytes, they aren't those 7.
set_option linter.panic false in
/-- What Linux makes of a file.

**Math:** loads : Byte* ⇀ Image

**English:** first come 64 bytes. They say that this is a program for a 64-bit Intel or AMD chip that wants to be at fixed addresses, where to begin, and how many entries there are. The
entries come right after that. Linux refuses a file if they take more than 65536 bytes, so there can be 1170 of them. There has to be something to put in memory. `none` means that we don't say what Linux does with such a file. -/
def loads (f : List Byte) : Option Image :=
  let count := field f 56 2
  if f.take 7 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ∧ field f 16 2 = 2 ∧ field f 18 2 = 62 ∧ field f 20 4 = 1 ∧ field f 32 8 = 64 ∧ field f 54 2 = 56 ∧ 56 * count ≤ 2 ^ 16 ∧ 64 + 56 * count ≤ f.length then do
    let parts := (← (List.range count).mapM fun k => entryAt f (64 + 56 * k)).flatten
    if parts ≠ [] ∧ Clear (2 ^ 16) parts then some ⟨BitVec.ofNat 64 (field f 24 8), parts⟩ else none
  else none

/-! ## A file of our own -/

/-- Where the file goes in memory. It's where such programs usually are. -/
def fileAt : Nat := 0x400000
/-- Where the program's own memory is. -/
def memoryAt : Nat := 0x10000000
/-- How many bytes there are in front of the code. -/
def front : Nat := 232
/-- Where the code is. -/
def codeAt : Word := BitVec.ofNat 64 (fileAt + front)

def entry (kind rights place inFile inMemory : Nat) : List Byte :=
  little 4 kind ++ little 4 rights ++ little 8 0 ++ little 8 place ++ little 8 place ++ little 8 inFile ++ little 8 inMemory ++ little 8 page

/-- A program file with this code, and this many boxes of memory.

**English:** the whole file goes to `fileAt`, with the code at the end. The memory is full of zeros, and isn't in the file. The code begins at its first byte. -/
def file (code : List Byte) (memory : Nat) : List Byte :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] ++ little 8 0 ++ little 2 2 ++ little 2 62 ++ little 4 1 ++ little 8 (fileAt + front) ++ little 8 64 ++ little 8 0 ++ little 4 0 ++
    little 2 64 ++ little 2 56 ++ little 2 3 ++ little 2 0 ++ little 2 0 ++ little 2 0 ++
    entry 1 5 fileAt (front + code.length) (front + code.length) ++ entry 1 6 memoryAt 0 memory ++ entry 0x6474e551 6 0 0 0 ++ code

theorem file_length (code : List Byte) (memory : Nat) : (file code memory).length = front + code.length := by
  simp [file, entry, little, front]; omega

theorem file_code (code : List Byte) (memory : Nat) : (file code memory).drop front = code := rfl

/-- **Math:** if front + |code| ≤ 2²⁷ and 0 < memory ≤ 2³¹ + 2³⁰, then loads(file(code, memory)) is the whole file at fileAt, zeros at memoryAt, and codeAt to begin with.

**English:** Linux gets out of the file what we put in. -/
theorem loads_file (code : List Byte) (memory : Nat) (short : front + code.length ≤ 2 ^ 27) (some_ : 0 < memory) (small : memory ≤ 2 ^ 31 + 2 ^ 30) :
    loads (file code memory) = some ⟨codeAt, [⟨BitVec.ofNat 64 fileAt, file code memory, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩]⟩ := by
  have len := file_length code memory
  -- Each number in front is where the reader looks for it.
  have get {i k : Nat} (n : Nat) (is : ((file code memory).drop i).take k = little k n) (fits : n < 256 ^ k) : field (file code memory) i k = n :=
    (congrArg number is).trans (number_little _ _ fits)
  have e₁ : entryAt (file code memory) 64 = some [⟨BitVec.ofNat 64 fileAt, file code memory, false⟩] := by
    have kind : field (file code memory) 64 4 = 1 := get 1 rfl (by decide)
    have rights : field (file code memory) (64 + 4) 4 = 5 := get 5 rfl (by decide)
    have offset : field (file code memory) (64 + 8) 8 = 0 := get 0 rfl (by decide)
    have place : field (file code memory) (64 + 16) 8 = fileAt := get fileAt rfl (by decide)
    have inFile : field (file code memory) (64 + 32) 8 = front + code.length := get _ rfl (by omega)
    have inMemory : field (file code memory) (64 + 40) 8 = front + code.length := get _ rfl (by omega)
    simp only [entryAt, kind, rights, offset, place, inFile, inMemory]
    refine (ite_eq_left ⟨trivial, trivial, by decide, by omega, trivial⟩).trans ?_
    rw [← len, List.drop_zero, List.take_length]
  have e₂ : entryAt (file code memory) (64 + 56) = some [⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩] := by
    have kind : field (file code memory) (64 + 56) 4 = 1 := get 1 rfl (by decide)
    have rights : field (file code memory) (64 + 56 + 4) 4 = 6 := get 6 rfl (by decide)
    have place : field (file code memory) (64 + 56 + 16) 8 = memoryAt := get memoryAt rfl (by decide)
    have inFile : field (file code memory) (64 + 56 + 32) 8 = 0 := get 0 rfl (by decide)
    have inMemory : field (file code memory) (64 + 56 + 40) 8 = memory := get _ rfl (by omega)
    simp only [entryAt, kind, rights, place, inFile, inMemory]
    exact (ite_eq_right fun h => absurd h.2.1 (by decide)).trans (ite_eq_left ⟨trivial, trivial, by decide, trivial⟩)
  have e₃ : entryAt (file code memory) (64 + 112) = some [] := by
    have kind : field (file code memory) (64 + 112) 4 = 0x6474e551 := get _ rfl (by decide)
    have rights : field (file code memory) (64 + 112 + 4) 4 = 6 := get 6 rfl (by decide)
    simp [entryAt, kind, rights]
  have count : field (file code memory) 56 2 = 3 := get 3 rfl (by decide)
  have begins : field (file code memory) 24 8 = fileAt + front := get _ rfl (by decide)
  have h₁ : field (file code memory) 16 2 = 2 := get 2 rfl (by decide)
  have h₂ : field (file code memory) 18 2 = 62 := get 62 rfl (by decide)
  have h₃ : field (file code memory) 20 4 = 1 := get 1 rfl (by decide)
  have h₄ : field (file code memory) 32 8 = 64 := get 64 rfl (by decide)
  have h₅ : field (file code memory) 54 2 = 56 := get 56 rfl (by decide)
  have parts : ((List.range 3).mapM fun k => entryAt (file code memory) (64 + 56 * k)) =
      some [[⟨BitVec.ofNat 64 fileAt, file code memory, false⟩], [⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩], []] := by
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp [e₁, e₂, e₃]
  have clear : Clear (2 ^ 16) [⟨BitVec.ofNat 64 fileAt, file code memory, false⟩, ⟨BitVec.ofNat 64 memoryAt, List.replicate memory 0, true⟩] := by
    have f : (BitVec.ofNat 64 fileAt).toNat = 0x400000 := by decide
    have m : (BitVec.ofNat 64 memoryAt).toNat = 0x10000000 := by decide
    simp only [Clear, f, m, len, List.length_replicate, page]
    simp only [front] at *
    exact ⟨by decide, List.ne_nil_of_length_pos (by omega), by omega, List.ne_nil_of_length_pos (by simpa using some_), by omega⟩
  simp only [loads, count, begins, h₁, h₂, h₃, h₄, h₅, len]
  refine (ite_eq_left ⟨rfl, trivial, trivial, trivial, trivial, trivial, by decide, by simp [front]⟩).trans ?_
  rw [parts]
  exact ite_eq_left ⟨nofun, clear⟩

end LeanLean.X86
