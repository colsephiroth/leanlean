#!/usr/bin/env python3
"""Is our description of Linux right?

Compares what Lean says with the Linux of this very computer, in five ways:

- One write at a time, from any registers: how many bytes come out, what the program gets back, and which registers change.
- One wait at a time, from any registers: whether it takes at least so long, what the program gets back, and which registers change.
- Program files: what's in memory when Linux has just started one, what may be done with it, and where the program begins. `readelf`, which other people wrote, has to see the same
  in them. There's also a file that's too much for Linux.
- Whole programs, one step after the other, from the first instruction to the last, next to what Lean says for each step. Linux takes the text in small bites, or says no on the way.
- The files at full speed, like any other program: into a pipe, into a file that may not get big enough, into a disk that's full, and with no output at all.

This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/CasesLinux.lean | scripts/compare_linux.py      (on Linux, on an Intel or AMD chip)
"""
import collections
import ctypes
import errno
import mmap
import os
import platform
import re
import resource
import signal
import subprocess
import sys
import tempfile
import threading
import time

# The same as in CasesLinux.lean.
ASK, TEXT, TEXT_SIZE, PAGE = 0x10000, 0x20000, 8192, 4096
filled = bytes((a * a // 7 + 3 * a) % 251 for a in range(TEXT, TEXT + TEXT_SIZE))
# The order in which Linux keeps the registers, and the order in which the chip counts them.
LINUX = "r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax pc cs flags rsp ss fs_base gs_base ds es fs gs".split()
CHIP = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
FLAGS = [0, 2, 4, 6, 7, 11]  # carry, parity, half, zero, sign, over
FLAG_BITS = sum(1 << b for b in FLAGS)
SYSCALL = b"\x0f\x05"
BAD_FILE, BAD_PLACE, TOO_BIG, FULL = 9, 14, 27, 28
WRITE, WAIT = 1, 35
# How many seconds these programs wait, all in all.
WAITS = {"countdown": 0.4, "life": 42}

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, STEP, GET, SET = 0, 9, 12, 13
regs = (ctypes.c_ulonglong * len(LINUX))()


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def get(pid):
    ptrace(GET, pid, regs)
    return dict(zip(LINUX, regs))


def put(pid, state):
    regs[:] = [state[n] for n in LINUX]
    ptrace(SET, pid, regs)


def step(pid, what):
    """One instruction. Gives back None, or the number that the program left if that was its last one."""
    ptrace(STEP, pid)
    status = os.waitpid(pid, 0)[1]
    if os.WIFEXITED(status):
        return os.WEXITSTATUS(status)
    if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGTRAP:
        sys.exit(f"{what}: Linux stopped it with signal {os.WSTOPSIG(status) if os.WIFSTOPPED(status) else os.WTERMSIG(status)}.")


def with_core(state, core, now=None):
    """The state with these numbers in it. If Lean says that nobody knows a flag, that's a 2. Then it's whatever it is `now`."""
    flags = core[1:7]
    out = dict(state, pc=core[0], **dict(zip(CHIP, core[7:])))
    out["flags"] = state["flags"] & ~FLAG_BITS | sum(f << b if f < 2 else (now or state)["flags"] & 1 << b for f, b in zip(flags, FLAGS))
    return out


def same(now, want, what):
    for n in LINUX:
        if n != "orig_rax" and now[n] != want[n]:
            sys.exit(f"{what}: Lean says {n} = {want[n]:#x}, and the computer {now[n]:#x}.")


def limit(pid, size):
    """No file may get bigger than this now. Linux takes what still fits, and says no after that."""
    resource.prlimit(pid, resource.RLIMIT_FSIZE, (size, resource.RLIM_INFINITY))


def ints(text):
    return [int(n) for n in text.split()]


def quiet():
    """Linux also sends a signal when a file gets too big. A program that doesn't expect it is over. We want to see what the program does with the error."""
    signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGXFSZ])


folder = tempfile.TemporaryDirectory()
# Linux doesn't start a file that somebody can still write to. A process that's just starting has a
# copy of every file that's open here, so no process starts while a file is being written.
no_file_open = threading.Lock()


def on_disk(name, file):
    path = os.path.join(folder.name, name)
    if not os.path.exists(path):
        with no_file_open, open(path, "wb") as f:
            f.write(file)
        os.chmod(path, 0o755)
    return path


full_speed = {}


def run_it(name, path):
    """A program at full speed: what it left, what it printed, and how many seconds that took."""
    with no_file_open:
        start = time.monotonic()
        program = subprocess.Popen([path], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        printed, complaints = program.communicate(timeout=200)
    finally:
        program.kill()
    full_speed[name] = (program.returncode, printed, complaints, time.monotonic() - start)


cases, threads = collections.defaultdict(list), {}
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    cases[kind].append(parts)
    # One of them takes a while, so they start before the other cases are there.
    if kind == "file":
        name, file = parts
        threads[name] = threading.Thread(target=run_it, args=(name, on_disk(name, bytes(ints(file)))))
        threads[name].start()
if any(len(cases[kind]) < least for kind, least in (("ask", 1000), ("wait", 100), ("load", 20), ("refuse", 1), ("run", 20), ("file", 6), ("said", 6))):
    sys.exit("The cases from Lean are missing.")

# One write at a time. `out` is a file that's only in memory, and both processes see it.
out, nowhere = os.memfd_create("out"), os.open("/dev/full", os.O_WRONLY)
pid = os.fork()
if pid == 0:
    for place, size, may in ((ASK, PAGE, mmap.PROT_READ | mmap.PROT_EXEC), (TEXT, TEXT_SIZE, mmap.PROT_READ | mmap.PROT_WRITE)):
        # 0x100000: exactly here, and only if nothing is here yet.
        if libc.mmap(place, size, may, mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | 0x100000, -1, 0) != place:
            os._exit(1)
    quiet()
    ptrace(TRACE_ME, 0)
    os.kill(os.getpid(), signal.SIGSTOP)
    os._exit(1)
if not os.WIFSTOPPED(os.waitpid(pid, 0)[1]):
    sys.exit("There's no room for the test pages.")
box = os.open(f"/proc/{pid}/mem", os.O_RDWR)
os.pwrite(box, SYSCALL + b"\xcc" * (PAGE - 2), ASK)
os.pwrite(box, filled, TEXT)
base = dict(get(pid), orig_rax=2**64 - 1)


def ask(number, *args):
    """Have the other process ask Linux for something else."""
    put(pid, dict(base, pc=ASK, rax=number, **dict(zip(("rdi", "rsi", "rdx"), args))))
    step(pid, "getting ready")
    return get(pid)["rax"]


said = collections.Counter()
output_is = None
for before, after, reply, text, no, _, _ in cases["ask"]:
    before, after, text = ints(before), ints(after), bytes(ints(text))
    took, error, rcx, r11 = ints(reply)
    count = before[7 + 2]
    # Make Linux say just that. EBADF: nothing is open there. EFBIG: the file may not get any bigger. ENOSPC: the disk is full.
    goal = {BAD_FILE: "closed", FULL: "full"}.get(error, "file")
    if goal != output_is:
        ask(3, 1) if goal == "closed" else ask(33, nowhere if goal == "full" else out, 1)
        output_is = goal
    os.ftruncate(out, 0)
    os.lseek(out, 0, os.SEEK_SET)
    limit(pid, 0 if error == TOO_BIG else took if 0 < took < count else resource.RLIM_INFINITY)
    state = with_core(base, before)
    # Linux never takes nothing at all from a file without an error. So that one is a write of nothing.
    put(pid, dict(state, rdx=0) if took == 0 and not error else state)
    step(pid, "a write")
    now = dict(get(pid), **({"rdx": count} if took == 0 and not error else {}))
    # Nobody promises anything about these two. Lean was told that this is what's in them.
    now.update(rcx=rcx, r11=r11)
    what = f"write {count} bytes, and Linux {'says no: ' + os.strerror(error) if error else f'takes {took}'}"
    same(now, with_core(state, after, now), what)
    if os.pread(out, TEXT_SIZE + 1, 0) != text:
        sys.exit(f"{what}: Lean says that other bytes come out.")
    said["an error" if error else "nothing" if took == 0 and count else "all of it" if took >= count else "a part"] += 1
if os.pread(box, TEXT_SIZE, TEXT) != filled or os.pread(box, PAGE, ASK)[:2] != SYSCALL:
    sys.exit("A write changed something in memory.")
limit(pid, resource.RLIM_INFINITY)
print(f"{len(cases['ask'])} writes ({', '.join(f'{n} {k}' for k, n in said.items())}): Linux {platform.release()} agrees.")

# One wait at a time.
longest = 0
for before, after, reply, text, no, _, nanos, there in cases["wait"]:
    before, after, nanos = ints(before), ints(after), int(nanos)
    _, error, rcx, r11 = ints(reply)
    state = with_core(base, before)
    os.pwrite(box, bytes(ints(there)), state["rdi"])
    # Linux says no if it can't look at how long to wait. So for a no, that's somewhere else, and Lean doesn't know.
    if error not in (0, BAD_PLACE):
        sys.exit("How should Linux say that?")
    put(pid, dict(state, rdi=8) if error else state)
    start = time.monotonic_ns()
    step(pid, "a wait")
    took = time.monotonic_ns() - start
    now = dict(get(pid), rcx=rcx, r11=r11, rdi=state["rdi"])
    what = f"wait, and Linux says no: {os.strerror(error)}" if error else f"wait for {nanos} ns"
    same(now, with_core(state, after, now), what)
    if took < nanos or bool(error) != (no == "1") or os.pread(box, 16, state["rdi"]) != bytes(ints(there)):
        sys.exit(f"{what}: it took {took} ns, and Lean says something else.")
    os.pwrite(box, filled, TEXT)
    longest = max(longest, nanos)
print(f"{len(cases['wait'])} waits, the longest one for {longest / 1e9:.3f} s: Linux agrees, and none was over too early.")
os.kill(pid, signal.SIGKILL)
os.waitpid(pid, 0)

def begin(path):
    """Start a program, and stop before its first instruction."""
    os.ftruncate(out, 0)
    os.lseek(out, 0, os.SEEK_SET)
    pid = os.fork()
    if pid == 0:
        os.dup2(out, 1)
        quiet()
        ptrace(TRACE_ME, 0)
        try:
            os.execv(path, [path])
        finally:
            os._exit(1)
    if not os.WIFSTOPPED(os.waitpid(pid, 0)[1]):
        sys.exit(f"Linux doesn't start {path}.")
    return pid, os.open(f"/proc/{pid}/mem", os.O_RDWR)


files = {}
for name, file, entry, parts in cases["load"]:
    file = bytes(ints(file))
    files[name] = path = on_disk(name, file)
    pid, box = begin(path)
    if get(pid)["pc"] != int(entry):
        sys.exit(f"{name} begins somewhere else.")
    want, listed = {}, []
    for part in parts.split("/"):
        (place, size, writes), data = (ints(p) for p in part.split(","))
        if os.pread(box, size, place) != (bytes(size) if writes else bytes(data)):
            sys.exit(f"{name}: Lean says that something else is at {place:#x}.")
        want.update((page, "rw-p" if writes else "r-xp") for page in range(place // PAGE * PAGE, place + size, PAGE))
        listed.append((place, size, "RW" if writes else "R E"))
    there = {}
    with open(f"/proc/{pid}/maps") as f:
        for line in f:
            where, may, *_, last = line.split()
            # The stack and a few pages of its own are always there.
            if not last.startswith("["):
                start, end = (int(n, 16) for n in where.split("-"))
                there.update((page, may) for page in range(start, end, PAGE))
    if there != want:
        sys.exit(f"{name}: Lean says that other pages are there, or with other rights.")
    os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0)
    os.close(box)
    seen = subprocess.run(["readelf", "-hlW", path], capture_output=True, text=True)
    first = re.search(r"Entry point address:\s+(\w+)", seen.stdout)
    loads = re.findall(r"^\s+LOAD\s+\w+ (\w+) \w+ \w+ (\w+) (.{3})", seen.stdout, re.M)
    if seen.stderr or seen.returncode or int(first[1], 16) != int(entry) or [(int(a, 16), int(n, 16), may.strip()) for a, n, may in loads] != listed:
        sys.exit(f"{name}: readelf sees something else in the file.\n{seen.stderr}{seen.stdout}")
print(f"{len(cases['load'])} program files: Linux puts the same bytes in the same places as Lean, and readelf agrees.")

for name, file in cases["refuse"]:
    try:
        subprocess.run([on_disk(name, bytes(ints(file)))], timeout=20)
        sys.exit(f"{name}: Linux starts it.")
    except OSError as e:
        if e.errno != errno.ENOEXEC:
            raise
print(f"{len(cases['refuse'])} program file that's too much for Linux: we don't take it either.")

steps, codes = 0, collections.Counter()
for name, replies, text, no, code, waited, cores in cases["run"]:
    replies = [ints(r) for r in replies.split("/")] if replies else []
    cores = [ints(c) for c in cores.split("/")]
    pid, box = begin(files[name])
    state = get(pid)
    if state["pc"] != cores[0][0]:
        sys.exit(f"{name} begins somewhere else.")
    # Anything in the registers, also in the stack pointer. The program has to get along with that.
    state = with_core(state, cores[0])
    put(pid, state)
    for i, core in enumerate(cores[1:], 1):
        what = f"{name}, step {i}"
        asks = os.pread(box, 2, state["pc"]) == SYSCALL and state["rax"] in (WRITE, WAIT)
        if asks:
            took, error, rcx, r11 = replies.pop(0) if replies else (2**64, 0, 0, 0)
            # To have Linux take less, we ask for less, and the program doesn't know. For a no, we ask Linux to look where nothing is.
            write = state["rax"] == WRITE
            other = {"rsi" if write else "rdi": 8} if error else {"rdx": min(took, state["rdx"])} if write else {}
            put(pid, dict(state, **other))
        left = step(pid, what)
        if left is not None:
            if i != len(cores) - 1 or str(left) != code:
                sys.exit(f"{what}: it's over, and leaves {left}.")
            break
        now = get(pid)
        if asks:
            now.update(rcx=rcx, r11=r11, rdx=state["rdx"], rsi=state["rsi"], rdi=state["rdi"])
        same(now, with_core(state, core, now), what)
        if asks:
            put(pid, now)
        state = now
        steps += 1
    else:
        sys.exit(f"{name} goes on, and Lean says that it's over.")
    os.close(box)
    if os.pread(out, 1000, 0) != bytes(ints(text)) or (code == "1") != (no == "1"):
        sys.exit(f"{name}: Lean says that something else comes out.")
    codes[code] += 1
print(f"{len(cases['run'])} runs from the first instruction to the last, {steps} steps in all: the computer agrees. {codes['0']} printed everything, and {codes['1']} got a no from Linux.")


def start(name, before=quiet, **how):
    done = subprocess.run([files[name]], preexec_fn=before, timeout=20, **how)
    return done.returncode


def small(size):
    quiet()
    resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))


text_of = {name: bytes(ints(text)) for name, text in cases["said"]}
for name, file in cases["file"]:
    text = text_of[name]
    threads[name].join()
    left, printed, complaints, seconds = full_speed[name]
    waits = WAITS.get(name, 0)
    if (left, complaints) != (0, b"") or printed != text:
        sys.exit(f"{name} prints {printed[:300]} and leaves {left}. The normal Lean program prints {text[:300]}.")
    if seconds < waits:
        sys.exit(f"{name} was done after {seconds} s, and it says that it waits for {waits} s.")
    if start(name, stdout=nowhere) != 1:
        sys.exit(f"{name} says that all went well, and the disk was full.")
    if start(name, lambda: os.close(1)) != 1:
        sys.exit(f"{name} says that all went well, and there was nowhere to print.")
    # A file that has room for some of the text: Linux takes that much, and then says no. For a long text, only a few sizes.
    for size in range(len(text) + 1) if len(text) < 1000 else (0, 1, 2, 3, 1000, 1607, 1608, 5000, 7777):
        with tempfile.TemporaryFile() as f:
            left = start(name, lambda: small(size), stdout=f)
            f.seek(0)
            if (left, f.read()) != (int(size < len(text)), text[:size]):
                sys.exit(f"{name} did something else when there was room for {size} bytes.")
    prints = f"prints {text.decode().strip()}" if len(text) < 100 else f"prints {len(text)} bytes in {seconds:.1f} s"
    print(f"{name}: {len(bytes(ints(file)))} bytes, and it {prints}, just as the normal Lean program does.")
