#!/usr/bin/env python3
"""Is our description of Linux right?

Compares what Lean says with the Linux of this very computer, in five ways:

- One write at a time, from any registers: how many bytes come out, what the program gets back, and which registers change.
- One wait at a time, from any registers: whether it takes at least so long, what the program gets back, and which registers change. And a few times the end of a program.
- Program files: what's in memory when Linux has just started one, what may be done with it, and where the program begins. `readelf`, which other people wrote, has to see the same
  in them. There's also a file that's too much for Linux.
- Whole programs, one step after the other, from the first instruction to the last, next to what Lean says for each step. Linux takes the text in small bites, or says no on the way.
- The files at full speed, like any other program: into a pipe, into a file that may not get big enough, into a disk that's full, and with no output at all.

And it gets some descriptions that are wrong on purpose, from WrongLinux.lean. It has to disagree with every one of them. So if a comparison leaves something out, it stops here.

This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/chips/CasesLinux.lean | scripts/chips/compare_linux.py      (on Linux, on an Intel or AMD chip)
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

from others import same_numbers, write_code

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
WRITE, WAIT, QUIT = 1, 35, 231

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, STEP, GET, SET, GET_POINTS, SET_POINTS = 0, 9, 12, 13, 14, 15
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


def get_points(pid):
    """The registers for numbers with a point, and the chip's setting for them."""
    points = ctypes.create_string_buffer(512)
    ptrace(GET_POINTS, pid, points)
    return points.raw


def with_points(points, core):
    """The same with these numbers in the registers. Each one has 16 bytes, from number 160 on, and the lower half comes first."""
    points = bytearray(points)
    for i, (v, upper) in enumerate(zip(core[23:39], core[39:55], strict=True)):
        points[160 + 16 * i:176 + 16 * i] = (upper << 64 | v).to_bytes(16, "little")
    return bytes(points)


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


def differs(now, want):
    return next((f"Lean says {n} = {want[n]:#x}, and the computer {now[n]:#x}" for n in LINUX if n != "orig_rax" and now[n] != want[n]), None)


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
    if kind == "seed":
        same_numbers(*parts)
    # One of them takes a while, so they start before the other cases are there.
    if kind == "file":
        name, file = parts
        threads[name] = threading.Thread(target=run_it, args=(name, on_disk(name, bytes(ints(file)))))
        threads[name].start()
if any(not cases[kind] for kind in ("ask", "load", "refuse", "run", "file", "said", "wrong", "end")):
    sys.exit("Some of the cases from Lean are missing.")

# One question at a time. `out` is a file that's only in memory, and both processes see it.
out, nowhere = os.memfd_create("out"), os.open("/dev/full", os.O_WRONLY)


def other_process():
    """Another process that waits for us, with the instruction and the text in it, and a way to look at its memory."""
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
    write_code(libc, pid, box, SYSCALL + b"\xcc" * (PAGE - 2), ASK)
    os.pwrite(box, filled, TEXT)
    return pid, box


def end_process(pid, box):
    os.close(box)
    try:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
    except (ProcessLookupError, ChildProcessError):
        pass  # It's over already.


pid, box = other_process()
base = dict(get(pid), orig_rax=2**64 - 1)


def ask(number, *args):
    """Have the other process ask Linux for something else."""
    put(pid, dict(base, pc=ASK, rax=number, **dict(zip(("rdi", "rsi", "rdx"), args))))
    step(pid, "getting ready")
    return get(pid)["rax"]


output_is = None
# How much longer a wait of a whole second was.
late = []


def ask_disagrees(before, own, there, reply, after, *seen):
    """What's wrong with what Lean says about one question, if anything is. `seen` is what somebody outside sees: the text that comes out, whether there was a no, the number that the program left, and how
    long it waited. Last come the boxes that change."""
    global output_is
    before, there, (took, error, rcx, r11) = ints(before), bytes(ints(there)), ints(reply)
    if own == "1":
        return after and "nobody promises what a core does with bytes that it has just written, and Lean says something"
    start = with_core(base, before)
    want, count, nanos = start["rax"], start["rdx"], 0
    if want == QUIT:
        pid2, box2 = other_process()
        put(pid2, start)
        left = step(pid2, "quitting")
        end_process(pid2, box2)
        # The program is over, so nobody can look at its registers. In Lean they stay as they were.
        return None if (after, *seen) == (" ".join(map(str, before)), "", "0", str(left), "0", "") else f"it's over and leaves {left}, and Lean says something else"
    asked = dict(start)
    text = bytearray(filled)
    if want == WRITE:
        # Make Linux say just that. EBADF: nothing is open there. EFBIG: the file may not get any bigger. ENOSPC: the disk is full.
        goal = {BAD_FILE: "closed", FULL: "full"}.get(error, "file")
        if goal != output_is:
            ask(3, 1) if goal == "closed" else ask(33, nowhere if goal == "full" else out, 1)
            output_is = goal
        os.ftruncate(out, 0)
        os.lseek(out, 0, os.SEEK_SET)
        limit(pid, 0 if error == TOO_BIG else took if 0 < took < count else resource.RLIM_INFINITY)
        # Linux never takes nothing at all from a file without an error. So that one is a write of nothing.
        if took == 0 and not error:
            asked["rdx"] = 0
    else:
        text[start["rdi"] - TEXT:start["rdi"] - TEXT + 16] = there
        nanos = int.from_bytes(there[:8], "little") * 10**9 + int.from_bytes(there[8:], "little")
        # Linux says no if it can't look at how long to wait. So for a no, that's somewhere else, and Lean doesn't know.
        if error not in (0, BAD_PLACE):
            sys.exit("How should Linux say that?")
        if error:
            asked["rdi"] = 8
    os.pwrite(box, text, TEXT)
    put(pid, asked)
    points = with_points(get_points(pid), before)
    ptrace(SET_POINTS, pid, points)
    begin_ = time.monotonic_ns()
    step(pid, "one question")
    lasted = time.monotonic_ns() - begin_
    now = get(pid)
    is_error = now["rax"] >= 2**64 - 4095
    if not after:
        # Then Linux doesn't take it either.
        return None if is_error else "Lean says that it has no meaning, and Linux does it"
    # What we changed so that Linux says that. And nobody promises anything about `rcx` and `r11`. Lean was told that this is what's in them.
    now.update({n: start[n] for n in asked if asked[n] != start[n] and n != "rax"}, rcx=rcx, r11=r11)
    after = ints(after)
    if wrong := differs(now, with_core(start, after, now)):
        return wrong
    if get_points(pid) != with_points(points, after):
        return "Lean says something else about the registers for numbers with a point"
    if after[1:7] != [2] * 6:
        return "nobody promises what's in the flags, and Lean says something about them"
    if want == WAIT and not is_error:
        if lasted < nanos:
            return f"it took {lasted} ns, and that's shorter than it should be"
        if nanos >= 10**9:
            late.append(lasted - nanos)
    came = os.pread(out, TEXT_SIZE + 1, 0) if want == WRITE else b""
    no = is_error or want == WRITE and now["rax"] == 0 and count != 0
    real = (" ".join(map(str, came)), "01"[no], "", "0" if is_error else str(nanos), "")
    if os.pread(box, TEXT_SIZE, TEXT) != text or os.pread(box, 2, ASK) != SYSCALL:
        return "it changes something in memory"
    names = "the text that comes out", "whether that's a no", "the number that it leaves", "how long it waits", "which boxes change"
    return next((f"{n}: Lean says {s[:80]!r}, and Linux {r[:80]!r}" for n, s, r in zip(names, seen, real) if s != r), None)


said = collections.Counter()
for case in cases["ask"]:
    before, (took, error, *_) = ints(case[0]), ints(case[3])
    what = {WRITE: "write", WAIT: "wait", QUIT: "quit"}[before[7]]
    if wrong := ask_disagrees(*case):
        sys.exit(f"{what}, from {case[0]}, and Linux should say {case[3]}: {wrong}.")
    count = before[7 + 2]
    said[f"{what} without a meaning" if not case[4] else what if what != "write" and not error else f"{what} with an error" if error else "write of nothing" if took == 0 and count else "write of all of it" if took >= count else
         "write of a part"] += 1
# Is that how long it waits, and not only the least? One of them could be late because the computer is busy, but not all of them.
if min(late) > 5 * 10**8:
    sys.exit("Every wait for a second takes much longer than that.")
print(f"{len(cases['ask'])} questions ({', '.join(f'{n} {k}' for k, n in said.items())}): Linux {platform.release()} agrees, and no wait was over too early.")


def begin(path):
    """Start a program, and stop before its first instruction. Gives back nothing if Linux doesn't start it."""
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
        return None
    return pid, os.open(f"/proc/{pid}/mem", os.O_RDWR)


files = {}


def load_disagrees(name, file, entry, parts):
    files[name] = path = on_disk(name, bytes(ints(file)))
    if not (started := begin(path)):
        return "Linux doesn't start it"
    pid, box = started
    try:
        if get(pid)["pc"] != int(entry):
            return "it begins somewhere else"
        want, listed = {}, []
        for part in filter(None, parts.split("/")):
            (place, size, writes), data = (ints(p) for p in part.split(","))
            # Nothing at all stands for zeros.
            try:
                there = os.pread(box, size, place)
            except OSError:
                return f"there's nothing at {place:#x}"
            if there != (bytes(data) if data else bytes(size)):
                return f"something else is at {place:#x}"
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
            return "other pages are there, or with other rights"
    finally:
        end_process(pid, box)
    seen = subprocess.run(["readelf", "-hlW", path], capture_output=True, text=True)
    first = re.search(r"Entry point address:\s+(\w+)", seen.stdout)
    loads = re.findall(r"^\s+LOAD\s+\w+ (\w+) \w+ \w+ (\w+) (.{3})", seen.stdout, re.M)
    if seen.stderr or seen.returncode or int(first[1], 16) != int(entry) or [(int(a, 16), int(n, 16), may.strip()) for a, n, may in loads] != listed:
        return f"readelf sees something else in the file.\n{seen.stderr}{seen.stdout}"
    return None


for case in cases["load"]:
    if wrong := load_disagrees(*case):
        sys.exit(f"{case[0]}: {wrong}.")
print(f"{len(cases['load'])} program files: Linux puts the same bytes in the same places as Lean, and readelf agrees.")

for name, file in cases["refuse"]:
    try:
        subprocess.run([on_disk(name, bytes(ints(file)))], timeout=20)
        sys.exit(f"{name}: Linux starts it.")
    except OSError as e:
        if e.errno != errno.ENOEXEC:
            raise
print(f"{len(cases['refuse'])} program file that's too much for Linux: we don't take it either.")


def run_disagrees(name, replies, text, no, code, waited, cores):
    replies = [ints(r) for r in replies.split("/")] if replies else []
    cores = [ints(c) for c in cores.split("/")]
    pid, box = begin(files[name])
    try:
        state = get(pid)
        if state["pc"] != cores[0][0]:
            return "it begins somewhere else"
        # Anything in the registers, also in the stack pointer. The program has to get along with that.
        state = with_core(state, cores[0])
        put(pid, state)
        refused, nanos = False, 0
        for i, core in enumerate(cores[1:], 1):
            asks = os.pread(box, 2, state["pc"]) == SYSCALL and state["rax"] in (WRITE, WAIT)
            if asks:
                took, error, rcx, r11 = replies.pop(0) if replies else (2**64, 0, 0, 0)
                # To have Linux take less, we ask for less, and the program doesn't know. For a no, we ask Linux to look where nothing is.
                write = state["rax"] == WRITE
                other = {"rsi" if write else "rdi": 8} if error else {"rdx": min(took, state["rdx"])} if write else {}
                put(pid, dict(state, **other))
            left = step(pid, f"{name}, step {i}")
            if left is not None:
                if i != len(cores) - 1 or str(left) != code:
                    return f"it's over after {i} steps, and leaves {left}"
                break
            now = get(pid)
            if asks:
                is_error = now["rax"] >= 2**64 - 4095
                refused |= is_error or write and now["rax"] == 0 and state["rdx"] != 0
                if not write and not is_error:
                    seconds, more = (int.from_bytes(os.pread(box, 8, state["rdi"] + k), "little") for k in (0, 8))
                    nanos += seconds * 10**9 + more
                now.update(rcx=rcx, r11=r11, rdx=state["rdx"], rsi=state["rsi"], rdi=state["rdi"])
            if wrong := differs(now, with_core(state, core, now)):
                return f"step {i}: {wrong}"
            if asks:
                put(pid, now)
            state = now
        else:
            return "it goes on, and Lean says that it's over"
    finally:
        end_process(pid, box)
    if os.pread(out, 1000, 0) != bytes(ints(text)):
        return "something else comes out"
    if refused != (no == "1") or refused != (code == "1"):
        return "Lean says something else about whether there was a no"
    return None if nanos == int(waited) else f"it waits for {nanos} ns, and Lean says {waited}"


codes, waits = collections.Counter(), {}
for case in cases["run"]:
    name, replies, _, _, code, waited, _ = case
    if wrong := run_disagrees(*case):
        sys.exit(f"{name}: {wrong}.")
    codes[code] += 1
    if not replies:
        waits[name] = int(waited) / 1e9
print(f"{len(cases['run'])} runs from the first instruction to the last, {sum(case[-1].count('/') for case in cases['run'])} steps in all: the computer agrees. {codes['0']} printed everything, and {codes['1']} got a no from Linux.")

# If somebody described Linux like this, would it be noticed?
for what, kind, *case in cases["wrong"]:
    if not {"ask": ask_disagrees, "load": load_disagrees, "run": run_disagrees}[kind](*case):
        sys.exit(f"This is wrong on purpose, and nobody notices: {what}.")
print(f"{len(cases['wrong'])} descriptions that are wrong on purpose: this Linux disagrees with every one of them.")
end_process(pid, box)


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
    # The long one has no run of its own above, and doesn't wait.
    wait = waits.get(name, 0)
    if (left, complaints) != (0, b"") or printed != text:
        sys.exit(f"{name} prints {printed[:300]} and leaves {left}. The normal Lean program prints {text[:300]}.")
    if seconds < wait:
        sys.exit(f"{name} was done after {seconds} s, and it says that it waits for {wait} s.")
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
