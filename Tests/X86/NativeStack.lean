import Tests.X86.CallsC
import LeanLean.X86.Native

/-! What happens if there isn't enough stack for a bit of C? Linux should stop the program. It's part of `lake exe native`, which starts itself once more for this, because the one that tries it is gone
afterwards.

It makes a stack of 65,536 boxes, with a page of 4,096 below it that nobody may touch, and a million boxes below that which belong to somebody else and are full of ones. `roomy` wants 200,000 boxes of
stack. So without a check on the way down, it lands in the million. -/

namespace Tests.Stack
open LeanLean Compile LeanLean.X86

/-- What the C compiler makes of `roomy` if nobody tells it to touch the stack on the way down. It takes all 199,896 boxes in one step: `sub rsp, 199896`. -/
def unchecked : List Byte := [
  0x48, 0x81, 0xec, 0xd8, 0x0c, 0x03, 0x00, 0x48, 0x8d, 0x44, 0x24, 0x90, 0x48, 0x89, 0x44, 0x24, 0x88, 0x48, 0x8b, 0x44, 0x24, 0x88, 0xc6,
  0x40, 0x08, 0x4d, 0x48, 0x8b, 0x44, 0x24, 0x88, 0x0f, 0xb6, 0x40, 0x08, 0x48, 0x01, 0xf8, 0x48, 0x81, 0xc4, 0xd8, 0x0c, 0x03, 0x00, 0xc3]

/-- Runs some code that's like `roomy` on a stack of `size` boxes. If it comes back, the answer is how many boxes of somebody else's memory are different then. If it can't even begin, it's 2⁶⁴ - 1. -/
macro "with_little_stack " c:ident " opaque " id:ident : command =>
  `(run_code $c in "void* (*)(void*)"
    "({ void* mmap(void*, size_t, int, int, int, long); int mprotect(void*, size_t, int); int pthread_attr_init(void*); int pthread_attr_setstack(void*, void*, size_t); \
        int pthread_create(unsigned long*, const void*, void* (*)(void*), void*); int pthread_join(unsigned long, void**); \
        size_t others = 1 << 20, page = 4096; uint64_t changed = -1; unsigned long thread; _Alignas(16) char how[256]; void* answer; \
        unsigned char* all = mmap(0, others + page + #1, 3, 0x22, -1, 0); \
        if (all != (void*)-1) { \
          for (size_t i = 0; i < others; i++) all[i] = 1; \
          if (!mprotect(all + others, page, 0) && !pthread_attr_init(how) && !pthread_attr_setstack(how, all + others + page, #1) && \
              !pthread_create(&thread, how, CODE, 0) && !pthread_join(thread, &answer)) { \
            changed = 0; for (size_t i = 0; i < others; i++) changed += all[i] != 1; } } \
        changed; })"
    opaque $id (size : UInt64) : BaseIO UInt64)

with_little_stack roomy.code opaque withOurs
with_little_stack unchecked opaque withUnchecked

/-- This is what the second program does. -/
def second (which : String) : IO Unit := do IO.println (← if which = "unchecked" then withUnchecked 65536 else withOurs 65536)

def main : IO Unit := do
  let run (which : String) := do IO.Process.output { cmd := (← IO.appPath).toString, args := #["too little stack", which] }
  -- 128 and 11: Linux stopped it, because it touched something that it may not.
  let ours ← run "ours"
  unless ours.exitCode = 139 && ours.stdout.isEmpty do throw (.userError s!"C went past the end of the stack, and nobody stopped it: {ours.exitCode}, {ours.stdout}")
  let other ← run "unchecked"
  unless other.exitCode = 0 && other.stdout = "9\n" do throw (.userError s!"the test itself: the C without a check should go past the end, and it says {other.exitCode}, {other.stdout}")
  IO.println "roomy, C that wants more stack than there is: Linux stops it. Without a check on the way down, it changes 9 boxes of somebody else's memory"

end Tests.Stack
