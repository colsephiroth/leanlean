import LeanLean

/-! # Conway's Game of Life

The rules, the way anybody would tell them, and a step that's quick, because it works out 64 cells at once. Then the proof that the two are the same. Nothing in here knows about machine code.
`Tests/X86/Life.lean` makes a program out of it. -/

namespace Life

/-! ## The rules -/

/-- **Math:** w : ℤ × ℤ → {false, true}

**English:** the world is a plane without an end, and each cell is alive or not. The first number says how far down it is, and the second one how far to the right. -/
abbrev World := Int → Int → Bool

/-- **Math:** |{(i, j) ∈ {-1, 0, 1}² ∖ {(0, 0)} : w(r + i, c + j)}|

**English:** how many of the eight cells around this one are alive. -/
def neighbors (w : World) (r c : Int) : Nat :=
  [w (r - 1) (c - 1), w (r - 1) c, w (r - 1) (c + 1),
   w r       (c - 1),              w r       (c + 1),
   w (r + 1) (c - 1), w (r + 1) c, w (r + 1) (c + 1)].count true

/-- One step of the game.

**Math:** life(w)(r, c) is true if neighbors(w, r, c) = 3, it's w(r, c) if neighbors(w, r, c) = 2, and else it's false

**English:** with three neighbors, a cell is alive next. With two, it stays as it is. With fewer it's too lonely, and with more it's too crowded. -/
def life (w : World) : World := fun r c =>
  match neighbors w r c with
  | 2 => w r c
  | 3 => true
  | _ => false

/-! ## A board

A computer can't hold a plane without an end. So a board is a tile, and the plane is covered with that same tile. Whoever leaves on the right comes back in on the left. -/

/-- A board is one row above the other, until there's the edge. A row is 64 cells, and each one is a bit of `cells`. The lowest bit is on the left. -/
inductive Board where
  | edge
  | row (cells : UInt64) (below : Board)

/-- The rows as a list, the top one first. -/
def Board.rows : Board → List UInt64
  | edge => []
  | row cells below => cells :: below.rows

/-- **Math:** for a board b with n rows, world(b)(r, c) is bit c mod 64 of row r mod n

**English:** the plane that a board stands for. A board without any rows stands for an empty one. -/
def Board.world (b : Board) : World := fun r c =>
  if h : 0 < b.rows.length then
    have : (r % b.rows.length).natAbs < b.rows.length := by
      have := Int.emod_lt_of_pos r (b := b.rows.length) (by omega); have := Int.emod_nonneg r (b := b.rows.length) (by omega); omega
    b.rows[(r % b.rows.length).natAbs].toBitVec.getLsbD (c % 64).natAbs
  else false

/-! ## A quick step -/

/-- All 64 cells of a row at once: is the neighbor on the left alive? -/
def left (x : UInt64) : UInt64 := x <<< 1 ||| x >>> 63
/-- The same for the neighbor on the right. -/
def right (x : UInt64) : UInt64 := x >>> 1 ||| x <<< 63

/-- **Math:** 2a + b = x + y + z for each of the 64 bits, where the answer is (b, a)

**English:** add three numbers of one bit each. That's 0 to 3, so the sum has two bits, and the lower one comes first. It's done for all 64 cells at the same time. -/
@[noinline] def sum (x y z : UInt64) : UInt64 × UInt64 := (x ^^^ y ^^^ z, x &&& y ||| z &&& (x ||| y))

/-- For each cell: how many are alive among this one and the two next to it? -/
@[noinline] def across (row : UInt64) : UInt64 × UInt64 := sum (left row) row (right row)

/-- The last part of `nextRow`. Above and below, there are `one` + 2 · `two` neighbors, and `many` says that there are more than three. -/
@[noinline] def settle (row one two many : UInt64) : UInt64 :=
  let (o, t) := sum (left row) (right row) one
  (two ^^^ t) &&& ~~~many &&& (o ||| row)

/-- The next row, from the row above, the row itself and the row below.

**English:** the neighbors get added up like on paper, with ones and twos, for all 64 cells at the same time. The sum is 2 or 3 if there's exactly one two in it. With a one on top of that it's 3, and that's life. Without, it's
2, and then it depends on the cell itself. -/
@[noinline] def nextRow (above row below : UInt64) : UInt64 :=
  let (a₁, a₂) := across above
  let (b₁, b₂) := across below
  let (two, many) := sum a₂ b₂ (a₁ &&& b₁)
  settle row (a₁ ^^^ b₁) two many

/-- Go up through the rows, from the lowest one to the top one. For every three in a row, the one in the middle has a next one, and that goes on top of `new`. -/
def slide (rows new : Board) : Board := match rows with
  | .row below rest => match rest with
    | .row row more => match more with
      | .row above _ => slide rest (.row (nextRow above row below) new)
      | .edge => new
    | .edge => new
  | .edge => new

/-- Put the rows of `b` on top of `new`, the lowest one last, so they're upside down. -/
def flipOnto (b new : Board) : Board := match b with
  | .edge => new
  | .row cells below => flipOnto below (.row cells new)

/-- The rows from the lowest one to the top one, with the top one below them once more, and the lowest one above them. That's how the board goes around. -/
def goAround (first : UInt64) (b flipped : Board) : Board := match flipped with
  | .edge => .edge
  | .row last _ => slide (.row first (flipOnto b (.row last .edge))) .edge

/-- One step for the whole board. -/
def Board.next (b : Board) : Board := match b with
  | .edge => .edge
  | .row first _ => goAround first b (flipOnto b .edge)

/-! ## The two are the same -/

/-- Cell `c` of a row. -/
private def cell (x : UInt64) (c : Nat) : Bool := x.toBitVec.getLsbD c

private theorem left_cell (x : UInt64) {c : Nat} (h : c < 64) : cell (left x) c = cell x ((c + 63) % 64) := by
  simp only [cell, left, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or]
  revert c; intro c h
  have a : (UInt64.toBitVec 1 % 64) = 1#64 := by decide
  have b : (UInt64.toBitVec 63 % 64) = 63#64 := by decide
  rw [a, b, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  simp only [BitVec.toNat_ofNat]
  by_cases z : c = 0
  · subst z; simp
  · rw [show (c + 63) % 64 = c - 1 by omega, BitVec.getLsbD_of_ge _ (63 % 2 ^ 64 + c) (by omega)]
    simp; omega

private theorem right_cell (x : UInt64) {c : Nat} (h : c < 64) : cell (right x) c = cell x ((c + 1) % 64) := by
  simp only [cell, right, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or]
  have a : (UInt64.toBitVec 1 % 64) = 1#64 := by decide
  have b : (UInt64.toBitVec 63 % 64) = 63#64 := by decide
  rw [a, b, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  simp only [BitVec.toNat_ofNat]
  by_cases z : c = 63
  · subst z; simp
  · rw [show (c + 1) % 64 = 1 % 2 ^ 64 + c by omega]
    simp; omega

/-- **English:** the adding is right, for each cell by itself. There are nine cells to look at, so Lean tries all 512 ways that they can be. -/
private theorem nextRow_cell (above row below : UInt64) {c : Nat} (h : c < 64) :
    cell (nextRow above row below) c =
      match [cell above ((c + 63) % 64), cell above c, cell above ((c + 1) % 64), cell row ((c + 63) % 64), cell row ((c + 1) % 64),
        cell below ((c + 63) % 64), cell below c, cell below ((c + 1) % 64)].count true with
      | 2 => cell row c
      | 3 => true
      | _ => false := by
  simp only [← left_cell _ h, ← right_cell _ h]
  simp only [cell, nextRow, across, sum, settle, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_not, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, h, decide_true, Bool.true_and]
  generalize (left above).toBitVec.getLsbD c = x₁, above.toBitVec.getLsbD c = x₂, (right above).toBitVec.getLsbD c = x₃, (left row).toBitVec.getLsbD c = x₄, row.toBitVec.getLsbD c = x₅,
    (right row).toBitVec.getLsbD c = x₆, (left below).toBitVec.getLsbD c = x₇, below.toBitVec.getLsbD c = x₈, (right below).toBitVec.getLsbD c = x₉
  revert x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉
  decide

/-- What `slide` puts on top. -/
private def slides : List UInt64 → List UInt64
  | below :: row :: above :: more => nextRow above row below :: slides (row :: above :: more)
  | _ => []

private theorem slides_length (l : List UInt64) : (slides l).length = l.length - 2 := by
  fun_induction slides l with
  | case1 b r a m ih => simp only [List.length_cons, ih] at *; omega
  | case2 l h => match l, h with
    | [], _ | [_], _ | [_, _], _ => rfl
    | b :: r :: a :: m, h => exact absurd rfl (h b r a m)

private theorem slides_at (l : List UInt64) (i : Nat) (h : i + 2 < l.length) (h' : i < (slides l).length) : (slides l)[i] = nextRow l[i + 2] l[i + 1] l[i] := by
  fun_induction slides l generalizing i with
  | case1 b r a m ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h) (by simpa using h')
  | case2 => simp at h'

private theorem slide_rows (rows new : Board) : (slide rows new).rows = (slides rows.rows).reverse ++ new.rows := by
  fun_induction slide rows new with
  | case1 new below row above more ih => rw [ih]; simp [Board.rows, slides]
  | _ => simp [Board.rows, slides]

private theorem flipOnto_rows (b new : Board) : (flipOnto b new).rows = b.rows.reverse ++ new.rows := by
  fun_induction flipOnto b new with
  | case1 => rfl
  | case2 _ _ _ ih => rw [ih]; simp [Board.rows]

/-- Row `i` of the next board. -/
private def rowAt (b : List UInt64) (i : Nat) (h : i < b.length) : UInt64 :=
  nextRow (b[(i + (b.length - 1)) % b.length]'(Nat.mod_lt _ (by omega))) b[i] (b[(i + 1) % b.length]'(Nat.mod_lt _ (by omega)))

private theorem next_rows (b : Board) : b.next.rows = List.ofFn fun i : Fin b.rows.length => rowAt b.rows i i.2 := by
  cases b with
  | edge => rfl
  | row first rest =>
    obtain ⟨l, hl⟩ : ∃ l, l = (Board.row first rest).rows := ⟨_, rfl⟩
    have pos : 0 < l.length := by rw [hl]; simp [Board.rows]
    have zero : l[0] = first := by simp only [hl]; rfl
    obtain ⟨last, more, e⟩ : ∃ last more, l.reverse = last :: more := by
      cases h : l.reverse with
      | nil => rw [List.reverse_eq_nil_iff] at h; simp [h] at pos
      | cons x xs => exact ⟨x, xs, rfl⟩
    have top : last = l[l.length - 1] := by
      have : l.reverse[0]'(by simpa using pos) = last := by simp only [e]; rfl
      rw [← this, List.getElem_reverse]; simp
    have f := flipOnto_rows (.row first rest) .edge
    rw [← hl, e] at f
    have is : (Board.row first rest).next.rows = (slides (first :: (l.reverse ++ [last]))).reverse := by
      rw [Board.next]; unfold goAround
      split
      · next h => rw [h] at f; simp [Board.rows] at f
      · next x y h =>
        rw [h] at f
        simp only [Board.rows, List.append_nil, List.cons.injEq] at f
        rw [slide_rows, Board.rows, Board.rows, flipOnto_rows, ← hl, f.1]; simp [Board.rows]
    rw [is, ← hl]
    have len : (slides (first :: (l.reverse ++ [last]))).length = l.length := by rw [slides_length]; simp
    apply List.ext_getElem
    · simp [len]
    · intro k h₁ h₂
      have hk : k < l.length := by simpa using h₂
      rw [List.getElem_reverse, List.getElem_ofFn, slides_at _ _ (by simp; omega)]
      simp only [len, rowAt]
      have at_ (j : Nat) (hj : j < (first :: (l.reverse ++ [last])).length) : (first :: (l.reverse ++ [last]))[j] = l[(2 * l.length - j) % l.length]'(Nat.mod_lt _ pos) := by
        have hj : j < l.length + 2 := by simpa using hj
        cases j with
        | zero => simp only [List.getElem_cons_zero, Nat.sub_zero, Nat.mul_mod_left, zero]
        | succ j =>
          rw [List.getElem_cons_succ]
          by_cases small : j < l.length
          · rw [List.getElem_append_left (by simpa using small), List.getElem_reverse]
            congr 1
            rw [show 2 * l.length - (j + 1) = l.length - 1 - j + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · obtain rfl : j = l.length := by omega
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero, top]
            congr 1
            rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [at_, at_, at_]
      congr 2
      · rw [show 2 * l.length - (l.length - 1 - k + 2) = k + (l.length - 1) by omega]
      · rw [show 2 * l.length - (l.length - 1 - k + 1) = k + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · rw [show 2 * l.length - (l.length - 1 - k) = k + 1 + l.length by omega, Nat.add_mod_right]

/-- **English:** the board keeps its size. -/
theorem next_length (b : Board) : b.next.rows.length = b.rows.length := by rw [next_rows, List.length_ofFn]

/-- **Math:** world(next(b)) = life(world(b))

**English:** the quick step does just what the rules say, on every board, for every cell of the endless plane. -/
theorem next_right (b : Board) : b.next.world = life b.world := by
  funext r c
  by_cases pos : 0 < b.rows.length
  · have pos' : 0 < b.next.rows.length := by rwa [next_length]
    have world (r c : Int) (i k : Nat) (hi : i < b.rows.length) (ei : r % b.rows.length = i) (ek : c % 64 = k) : b.world r c = cell b.rows[i] k := by
      simp only [Board.world, pos, ↓reduceDIte, ei, ek, Int.natAbs_natCast]; rfl
    obtain ⟨i, ei⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg r (b := b.rows.length) (by omega))
    obtain ⟨k, ek⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg c (b := 64) (by omega))
    have hi : i < b.rows.length := by have := Int.emod_lt_of_pos r (b := b.rows.length) (by omega); omega
    have hk : k < 64 := by omega
    have up : (r - 1) % b.rows.length = ((i + (b.rows.length - 1)) % b.rows.length : Nat) := by
      rw [Int.natCast_emod, show ((i + (b.rows.length - 1) : Nat) : Int) = i - 1 + b.rows.length by omega, Int.add_emod_right, ← ei, Int.emod_sub_emod]
    have down : (r + 1) % b.rows.length = ((i + 1) % b.rows.length : Nat) := by rw [Int.natCast_emod, Int.natCast_add, ← ei, Int.emod_add_emod]; rfl
    have west : (c - 1) % 64 = ((k + 63) % 64 : Nat) := by omega
    have east : (c + 1) % 64 = ((k + 1) % 64 : Nat) := by omega
    have new : b.next.world r c = cell (rowAt b.rows i hi) k := by
      simp only [Board.world, next_length, pos, ei, ek, Int.natAbs_natCast]
      simp only [next_rows, List.getElem_ofFn, ↓reduceDIte]; rfl
    have above := Nat.mod_lt (i + (b.rows.length - 1)) pos
    have below := Nat.mod_lt (i + 1) pos
    rw [new, rowAt, nextRow_cell _ _ _ hk, life, neighbors, world _ _ _ _ above up west, world _ _ _ _ above up ek, world _ _ _ _ above up east, world _ _ _ _ hi ei west, world _ _ _ _ hi ei ek,
      world _ _ _ _ hi ei east, world _ _ _ _ below down west, world _ _ _ _ below down ek, world _ _ _ _ below down east]
  · have none_ (b : Board) (h : ¬ 0 < b.rows.length) (r c : Int) : b.world r c = false := by simp only [Board.world, h, ↓reduceDIte]
    rw [none_ _ (by rwa [next_length]), life, neighbors]; simp [none_ b pos]

end Life
