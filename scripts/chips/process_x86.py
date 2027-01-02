"""Another process on this x86-64 computer, for `steps_x86.py` and `compare_x86.py`: they put code and numbers in there, let the chip run it, and look at everything again."""
import ctypes
import mmap
import os
import signal
import sys

# The order in which Linux keeps the registers, and the order in which the chip counts them.
LINUX = ("r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax pc cs flags rsp ss fs_base gs_base ds es fs gs").split()
CHIP = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, GO, STEP, GET, SET, GET_REST, SET_REST = 0, 7, 9, 12, 13, 14, 15
READ_RUN, READ_WRITE = mmap.PROT_READ | mmap.PROT_EXEC, mmap.PROT_READ | mmap.PROT_WRITE
# Where the setting for numbers with a point is in what `rest` gives back. The chip notes in its lowest six bits what happened in a calculation. And where the registers are: 16 bytes for each.
SETTING, POINTS = 24, 160
# The flag that says in which direction text gets copied. No code may leave it in another way.
DIRECTION = 1 << 10


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def other_process(pages):
    """A process that waits for us, with memory at these places: where, how many bytes, and what it may do with them. There's nothing right behind any of them."""
    pid = os.fork()
    if pid == 0:
        for place, size, may in pages:
            # 0x100000: exactly here, and only if nothing is here yet.
            if libc.mmap(place, size, may, mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | 0x100000, -1, 0) != place:
                os._exit(1)
        ptrace(TRACE_ME, 0)
        os.kill(os.getpid(), signal.SIGSTOP)
        os._exit(1)
    if not os.WIFSTOPPED(os.waitpid(pid, 0)[1]):
        sys.exit("There's no room for the test pages.")
    with open(f"/proc/{pid}/maps") as f:
        taken = [tuple(int(n, 16) for n in line.split()[0].split("-")) for line in f]
    if any(start <= place + size < end for place, size, _ in pages for start, end in taken):
        sys.exit("There's something right after a test page.")
    return pid


def rest(pid):
    """Everything about numbers with a point. Only the instructions for those should change any of it, and nothing should change the chip's setting for them."""
    out = ctypes.create_string_buffer(512)
    ptrace(GET_REST, pid, out)
    return out.raw
