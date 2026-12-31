// Runs compiled functions on this chip. Lean's own values go in, box by box, because `leanLayout` is Lean's own layout. What comes out is written down as text, the same way for our memory and for Lean's.
#include <lean/lean.h>

// Lean's own C compiler comes without the files that say these.
void *mmap(void*, size_t, int, int, int, long), *realloc(void*, size_t), *memcpy(void*, const void*, size_t), *memset(void*, int, size_t);
int madvise(void*, size_t, int);
_Noreturn void abort(void);

// Two functions in LeanLean are only there as machine code. Nobody calls them here.
void* leanlean_read(void) { abort(); }
void* leanlean_write(void) { abort(); }

enum { DESK = 4096, NOTE = 4088, TOP = 3672 };
static const uint64_t POOL = 1ull << 32, STACK = 1ull << 30, CODE = 1ull << 26;
static uint8_t *pool, *stack, *code;
static uint64_t next;

static uint64_t word(uint64_t at) { return *(uint64_t*)at; }
static uint8_t tag(uint64_t w) { return ((uint8_t*)w)[7]; }

// The text for a value.
static char* text; static size_t used, room;
static void add(const char* s, size_t n) {
  if (used + n + 1 > room) { room = 2 * (used + n + 1); text = realloc(text, room); }
  memcpy(text + used, s, n); used += n; text[used] = 0;
}
static void dec(uint64_t x) { char b[20]; int i = 20; do b[--i] = '0' + x % 10; while (x /= 10); add(b + i, 20 - i); }
static void hex(uint64_t x, int digits) { while (digits-- > 0) add(&"0123456789abcdef"[x >> 4 * digits & 15], 1); }
static void say(uint64_t w) {
  if (used > (1 << 24)) return;
  if (w & 1) { dec(w >> 1); return; }
  uint8_t t = tag(w);
  if (t <= 244) {
    int links = ((uint8_t*)w)[6], size = *(uint16_t*)(w + 4);
    add("(", 1); dec(t);
    for (int i = 0; i < links; i++) { add(" ", 1); say(word(w + 8 + 8 * i)); }
    if (size > 8 + 8 * links) add(" #", 2);
    for (int i = 8 + 8 * links; i < size; i++) hex(*(uint8_t*)(w + i), 2);
    add(")", 1);
  } else if (t == 246) {
    add("[", 1); dec(word(w + 8)); add(":", 1);
    for (uint64_t i = 0; i < word(w + 8); i++) { add(" ", 1); say(word(w + 24 + 8 * i)); }
    add("]", 1);
  } else if (t == 248) {
    add("<", 1); dec(word(w + 8)); add(":", 1);
    for (uint64_t i = 0; i < word(w + 8); i++) hex(*(uint8_t*)(w + 24 + i), 2);
    add(">", 1);
  } else if (t == 249) {
    add("\"", 1); dec(word(w + 24)); add(" ", 1); add((char*)w + 32, word(w + 8) - 1); add("\"", 1);
  } else if (t == 250) {
    int32_t k = *(int32_t*)(w + 12); uint64_t d = word(w + 16);
    add(k < 0 ? "-0x" : "0x", k < 0 ? 3 : 2); if (k < 0) k = -k;
    while (k-- > 0) hex(word(d + 8 * k), 16);
  } else { add("?", 1); dec(t); };
}
static lean_obj_res said(void) { lean_obj_res r = lean_mk_string_from_bytes(text ? text : "", used); used = 0; return r; }

// The number in a value that's nothing but a number.
static uint64_t number(lean_object* o) {
  if (lean_is_scalar(o)) return lean_unbox(o);
  if (tag((uint64_t)o) == 250) return word(word((uint64_t)o + 16));
  return word((uint64_t)o + 8);
}

// A shape says how a value is handed over: n is a number, v is a value in memory, u is nothing at all, and P with two shapes behind it is a pair, one part after the other.
static void say_words(const char** k, uint64_t** w) {
  switch (*(*k)++) {
    case 'P': add("(", 1); say_words(k, w); add(" ", 1); say_words(k, w); add(")", 1); break;
    case 'u': add("()", 2); break;
    case 'v': if (**w) say(*(*w)++); else add("out of memory", 13); break;
    default: dec(*(*w)++);
  }
}
static void say_lean(const char** k, lean_object* o) {
  switch (*(*k)++) {
    case 'P': add("(", 1); say_lean(k, lean_ctor_get(o, 0)); add(" ", 1); say_lean(k, lean_ctor_get(o, 1)); add(")", 1); break;
    case 'u': add("()", 2); break;
    case 'v': say((uint64_t)o); break;
    default: dec(number(o));
  }
}

LEAN_EXPORT lean_obj_res corpus_say(b_lean_obj_arg o, b_lean_obj_arg shape) {
  used = 0;
  const char* k = lean_string_cstr(shape);
  say_lean(&k, o);
  return said();
}

// Lean's value, copied into the pool. 0 if there's something in it that can't go there.
static uint64_t block(uint64_t n) {
  n = (n + 7) / 8 * 8; if (n < 16) n = 16;
  if (n >= TOP) { uint64_t k = 4096; while (k < n) k *= 2; n = k; }
  uint64_t at = next; next += n; if (next > (uint64_t)pool + POOL) lean_internal_panic("the pool is too small");
  return at;
}
static uint64_t put(lean_object* o) {
  uint64_t w = (uint64_t)o;
  if (w & 1) return w;
  uint8_t t = tag(w); uint64_t to;
  if (t <= 244) {
    int links = ((uint8_t*)w)[6], size = *(uint16_t*)(w + 4);
    to = block(size); memcpy((void*)to, o, size);
    for (int i = 0; i < links; i++) { uint64_t x = put((lean_object*)word(w + 8 + 8 * i)); if (!x) return 0; *(uint64_t*)(to + 8 + 8 * i) = x; }
  } else if (t == 246) {
    uint64_t n = word(w + 8), size = 32; while (size < 24 + 8 * n) size *= 2;
    to = block(size); memset((void*)to, 0, 8); ((uint8_t*)to)[7] = t; *(uint64_t*)(to + 8) = n; *(uint64_t*)(to + 16) = (size - 24) / 8;
    for (uint64_t i = 0; i < n; i++) { uint64_t x = put((lean_object*)word(w + 24 + 8 * i)); if (!x) return 0; *(uint64_t*)(to + 24 + 8 * i) = x; }
  } else if (t == 249) {
    uint64_t n = word(w + 8), size = 32; while (size < 32 + n) size *= 2;
    to = block(size); memset((void*)to, 0, 8); ((uint8_t*)to)[7] = t; *(uint64_t*)(to + 8) = n; *(uint64_t*)(to + 16) = size - 32; *(uint64_t*)(to + 24) = word(w + 24);
    memcpy((void*)(to + 32), (void*)(w + 32), n);
  } else if (t == 250) {
    int32_t s = *(int32_t*)(w + 12); uint64_t k = s < 0 ? -s : s, size = 32; while (size < 24 + 8 * k) size *= 2;
    to = block(size); memset((void*)to, 0, 8); ((uint8_t*)to)[7] = t; *(uint32_t*)(to + 8) = (size - 24) / 8; *(int32_t*)(to + 12) = s; *(uint64_t*)(to + 16) = to + 24;
    memcpy((void*)(to + 24), (void*)word(w + 16), 8 * k);
  } else return 0;
  *(uint32_t*)to = 1;
  return to;
}

// Calls the code with a stack of its own. The first six words go into the registers, and `more` of them, an even number, on the stack. The two that an answer can be in come back in the place of the first ones.
enum { MOST = 128 };
void corpus_call(void* code, uint64_t* words, void* stack, uint64_t more);
__asm__(".text\n.globl corpus_call\ncorpus_call:\n push %rbx\n push %rbp\n push %r12\n push %r13\n push %r14\n push %r15\n mov %rsp, %rbx\n mov %rdx, %rsp\n push %rbx\n push %rsi\n mov %rsp, %rbp\n mov %rdi, %rax\n mov %rsi, %r10\n"
        " jmp 2f\n1: push 40(%r10,%rcx,8)\n dec %rcx\n2: test %rcx, %rcx\n jnz 1b\n"
        " mov (%r10), %rdi\n mov 8(%r10), %rsi\n mov 16(%r10), %rdx\n mov 24(%r10), %rcx\n mov 32(%r10), %r8\n mov 40(%r10), %r9\n call *%rax\n mov %rbp, %rsp\n pop %rsi\n mov %rax, (%rsi)\n mov %rdx, 8(%rsi)\n pop %rsp\n pop %r15\n pop %r14\n pop %r13\n pop %r12\n pop %rbp\n pop %rbx\n ret\n");

// Puts one of Lean's values where the call expects it. If that isn't possible, this says so with a 0.
static int hand(const char** k, lean_object* o, uint64_t* words, size_t* n) {
  char c = *(*k)++;
  if (c == 'P') return hand(k, lean_ctor_get(o, 0), words, n) && hand(k, lean_ctor_get(o, 1), words, n);
  if (c == 'u') return 1;
  if (*n == MOST) return 0;
  uint64_t w = words[(*n)++] = c == 'n' ? number(o) : put(o);
  return c == 'n' || w;
}

// `kinds` says what goes in: d for the desk, h for where the code of the new functions ends, and a shape for each argument. `answer` is a shape too. The text is what came out.
LEAN_EXPORT lean_obj_res corpus_run(b_lean_obj_arg bytes, b_lean_obj_arg others, b_lean_obj_arg kinds, b_lean_obj_arg args, b_lean_obj_arg answer, lean_obj_arg world) {
  if (!pool) {
    pool = mmap(0, POOL, 3, 0x4022, -1, 0);
    stack = mmap(0, STACK, 3, 0x4022, -1, 0);
    code = mmap(0, CODE, 7, 0x4022, -1, 0);
    if (pool == (void*)-1 || stack == (void*)-1 || code == (void*)-1) lean_internal_panic("no memory to run in");
  } else madvise(pool, POOL, 4);
  used = 0;
  size_t n = lean_sarray_size(bytes), m = lean_sarray_size(others);
  if (n + m + 64 > CODE) lean_internal_panic("too much code");
  memset(code, 0xcc, n + m + 64); memcpy(code, lean_sarray_cptr(bytes), n); memcpy(code + n + 16, lean_sarray_cptr(others), m);
  uint64_t words[MOST] = {0}; const char* k = lean_string_cstr(kinds); size_t j = 0, w = 0;
  next = (uint64_t)pool + DESK;
  while (*k) {
    if (*k == 'd' && w < MOST) { words[w++] = (uint64_t)pool; k++; }
    else if (*k == 'h' && w < MOST) { words[w++] = (uint64_t)code + n + 16 + m; k++; }
    else if (!hand(&k, lean_array_get_core(args, j++), words, &w)) { add("can't hand this over", 20); return said(); }
  }
  *(uint64_t*)pool = next; *(uint64_t*)(pool + 8) = (uint64_t)pool + POOL; *(uint64_t*)(pool + NOTE) = STACK - 65536;
  corpus_call(code, words, stack + STACK - 4096, w > 6 ? (w - 5) / 2 * 2 : 0);
  const char* a = lean_string_cstr(answer); uint64_t* out = words;
  say_words(&a, &out);
  return said();
}
