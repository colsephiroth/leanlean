import LeanLean.Compiler.PoolCode
import LeanLean.Compiler.C
import LeanLean.Compiler.LeansData
import LeanLean.Machine.X86.Target
import LeanLean.Machine.Arm.Target

/-! # Layer 5: the numbers that Lean keeps in its own values, from Lean's own C

Each `Name`, `Level` and `Expr` has a number in its cell that says things about it, and part of that is a hash. Whoever makes a new one has to work out that number. In Lean's own code, most of the way there ends in a function
that's only written in C. Lean says nothing about what comes out of those: they're `opaque`.

So nobody can prove anything about them. A function that makes such a value calls the same C, and its claim has a condition for each bit of it: `trust_mixHash`, for example, says that these bytes give what Lean calls `mixHash`.
Nothing here works out a hash in a way of its own.

The C is copied from Lean 4.37.0: from `lean.h`, `runtime/hash.cpp`, `runtime/mpz.cpp`, `runtime/object.cpp`, `kernel/level.cpp` and `kernel/expr.cpp`. Two things are different, and both are only about how the numbers come in:

- **Whole numbers instead of addresses.** Lean's C gets a depth or a range as a `Nat`, and stops the whole program if it's too large. Here it's a number in a register, and if it's too large, the answer is 0. Nobody uses that one: a function that would need it gives up, as it does when there's no room.
- **Yes and no in one number.** `Expr.mkData` has seven arguments, and a PC hands over six. So the four that only say yes or no are the four lowest bits of one number. -/

namespace LeanLean
open Lean

/-- The same C for both kinds of computer. -/
local macro "leans_c " f:ident " := " c:str : command => `(c_code $f stack 0 := $c
c_code $f for arm stack 0 := $c)

leans_c mixHash := "
uint64_t lean_uint64_mix_hash(uint64_t h, uint64_t k) {
    uint64_t m = 0xc6a4a7935bd1e995;
    uint64_t r = 47;
    k *= m;
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h *= m;
    return h;
}"

leans_c mixHash32 := "
uint32_t lean_uint32_mix_hash(uint32_t h, uint32_t k) {
    k *= 0xcc9e2d51;
    k ^= k >> 15;
    k *= 0x1b873593;
    h ^= k;
    h = (h << 13) | (h >> 19);
    return h * 5 + 0xe6546b64;
}"

leans_c Expr.mkAppData := "
static uint32_t lean_uint32_mix_hash(uint32_t h, uint32_t k) {
    k *= 0xcc9e2d51;
    k ^= k >> 15;
    k *= 0x1b873593;
    h ^= k;
    h = (h << 13) | (h >> 19);
    return h * 5 + 0xe6546b64;
}
#define max(a, b) ((a) > (b) ? (a) : (b))
static uint16_t get_approx_depth(uint64_t data) { return (data >> 32) & 255; }
static uint32_t get_bvar_range(uint64_t data) { return data >> 44; }

uint64_t lean_expr_mk_app_data(uint64_t fData, uint64_t aData) {
    uint16_t depth = max(get_approx_depth(fData), get_approx_depth(aData)) + 1;
    if (depth > 255) depth = 255;
    uint32_t range = max(get_bvar_range(fData), get_bvar_range(aData));
    uint32_t h = lean_uint32_mix_hash((uint32_t) fData, (uint32_t) aData);
    return ((fData | aData) & (((uint64_t) 15) << 40)) | ((uint64_t) h) | (((uint64_t) depth) << 32) | (((uint64_t) range) << 44);
}"

leans_c exprData := "
static uint64_t lean_expr_mk_data(uint32_t hash, uint64_t range, uint32_t approxDepth, uint8_t hasFVar, uint8_t hasExprMVar, uint8_t hasLevelMVar, uint8_t hasLevelParam) {
    if (approxDepth > 255) approxDepth = 255;
    uint32_t r = (uint32_t) range;
    return ((uint64_t) hash) + (((uint64_t) approxDepth) << 32) + (((uint64_t) hasFVar) << 40)
    + (((uint64_t) hasExprMVar) << 41) + (((uint64_t) hasLevelMVar) << 42) + (((uint64_t) hasLevelParam) << 43)
    + (((uint64_t) r) << 44);
}
uint64_t exprData(uint32_t hash, uint64_t range, uint32_t approxDepth, uint64_t marks) {
    if (range > 1048575) return 0;
    return lean_expr_mk_data(hash, range, approxDepth, marks & 1, marks >> 1 & 1, marks >> 2 & 1, marks >> 3 & 1);
}"

leans_c levelData := "
static uint64_t lean_level_mk_data(uint64_t h, uint64_t d, uint8_t hasMVar, uint8_t hasParam) {
    uint32_t h1 = (uint32_t) h;
    return ((uint64_t) h1) + (((uint64_t) hasMVar) << 32) + (((uint64_t) hasParam) << 33) + (((uint64_t) d) << 40);
}
uint64_t levelData(uint64_t h, uint64_t depth, uint64_t marks) {
    if (depth > 16777215) return 0;
    return lean_level_mk_data(h, depth, marks & 1, marks >> 1 & 1);
}"

/-- The hash of a string in a pool, whose cell is at `w`. -/
noncomputable def textHash (desk : Erased Word) (s : Erased String) (w : Word) (R : Erased (List Holder)) (P : @& Pool)
    (_ : Fine leanCounts desk.out P.bytes.out (.value w (made s.out) :: R.out)) : UInt64 := s.out.hash

leans_c textHash := "
static uint64_t MurmurHash64A(const void * key, uint64_t len, uint64_t seed) {
    const uint64_t m = 0xc6a4a7935bd1e995;
    const int r = 47;

    uint64_t h = seed ^ (len * m);

    const unsigned char * data = (const unsigned char *) key;
    const unsigned char * end = data + (len/8)*8;

    while (data != end) {
        uint64_t k;
        __builtin_memcpy(&k, data, 8);
        data += 8;

        k *= m;
        k ^= k >> r;
        k *= m;

        h ^= k;
        h *= m;
    }

    const unsigned char * data2 = (const unsigned char *) data;

    switch (len & 7) {
    case 7: h ^= ((uint64_t) data2[6]) << 48; __attribute__((fallthrough));
    case 6: h ^= ((uint64_t) data2[5]) << 40; __attribute__((fallthrough));
    case 5: h ^= ((uint64_t) data2[4]) << 32; __attribute__((fallthrough));
    case 4: h ^= ((uint64_t) data2[3]) << 24; __attribute__((fallthrough));
    case 3: h ^= ((uint64_t) data2[2]) << 16; __attribute__((fallthrough));
    case 2: h ^= ((uint64_t) data2[1]) << 8; __attribute__((fallthrough));
    case 1: h ^= ((uint64_t) data2[0]);
            h *= m;
    };

    h ^= h >> r;
    h *= m;
    h ^= h >> r;

    return h;
}

// What's in the cell of a string, as in `lean.h`.
typedef struct { int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8; uint64_t m_size; uint64_t m_capacity; uint64_t m_length; char m_data[]; } lean_string_object;

uint64_t textHash(const lean_string_object * s) {
    uint64_t sz = s->m_size - 1;
    return MurmurHash64A(s->m_data, sz, 11);
}"

/-- The hash of a number in a pool, whose word is `w`: `Literal.natHash n`. -/
noncomputable def numberHash (desk : Erased Word) (n : Erased Nat) (w : Word) (R : Erased (List Holder)) (P : @& Pool)
    (_ : Fine leanCounts desk.out P.bytes.out (.value w (made n.out) :: R.out)) : UInt64 := Literal.natHash n.out

leans_c numberHash := "
static uint64_t lean_uint64_mix_hash(uint64_t h, uint64_t k) {
    uint64_t m = 0xc6a4a7935bd1e995;
    uint64_t r = 47;
    k *= m;
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h *= m;
    return h;
}
static uint64_t hash_digits(uint64_t const * ds, uint64_t sz) {
    while (sz > 0 && ds[sz - 1] == 0) sz--;
    uint64_t h = 0;
    for (uint64_t i = 0; i < sz; i++) {
        uint64_t w = ds[i];
        h = i == 0 ? w : lean_uint64_mix_hash(h, w);
    }
    return h;
}

// What's in the cell of a large number, as in `lean.h` and `gmp.h`.
typedef struct { int m_rc; unsigned m_cs_sz:16; unsigned m_other:8; unsigned m_tag:8; int alloc; int size; uint64_t * digits; } mpz_object;

uint64_t numberHash(uint64_t a) {
    if (a & 1) return a >> 1;
    const mpz_object * n = (const mpz_object *) a;
    return hash_digits(n->digits, n->size);
}"

/-! ## The few steps that aren't C

These are ordinary Lean, and proved like anything else. -/

compile_def larger
compile_def largest
compile_def oneLess
compile_def oneOf
compile_def bitFor
compile_def larger for arm
compile_def largest for arm
compile_def oneLess for arm
compile_def oneOf for arm
compile_def bitFor for arm

/-! ## What the compiler knows about them -/

/-- A yes or no that's in a word already is 1 or 0 in there, so that's all there is to `bitFor`. -/
theorem Fine.bit_in {L : Layout} {C : Counts L} {desk : BitVec 64} {c : Piece} {w : Word} {R : List Holder} {x : Bool} {i : InWord} (h : Fine C desk c (.value w (.number 1 x.toNat) :: R)) (is : L.alone 1 = some i) :
    bitFor x = .ofBitVec (w >>> i.shift) := by
  rw [(h.number_in is).1]; cases x <;> decide

theorem textHash_is (desk : Erased Word) (s : String) (w : Word) (R : Erased (List Holder)) (P : Pool) (h : Fine leanCounts desk.out P.bytes.out (.value w (made (Erased.mk s).out) :: R.out)) :
    s.hash = .ofBitVec (noted (textHash desk (.mk s) w R P h).toBitVec) := (congrArg String.hash (Erased.out_mk s)).symm
theorem numberHash_is (desk : Erased Word) (n : Nat) (w : Word) (R : Erased (List Holder)) (P : Pool) (h : Fine leanCounts desk.out P.bytes.out (.value w (made (Erased.mk n).out) :: R.out)) :
    Literal.natHash n = .ofBitVec (noted (numberHash desk (.mk n) w R P h).toBitVec) := (congrArg Literal.natHash (Erased.out_mk n)).symm

end LeanLean
