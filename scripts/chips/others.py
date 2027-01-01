"""What the comparisons have in common when they look after another process or draw random numbers."""
import errno
import os
import random
import struct
import sys

POKE = 5


def same_numbers(seed):
    """Go on from the random numbers that the cases from Lean began with, and say how to get the same ones again."""
    random.seed(int(seed))
    print(f"Random numbers: seed {seed}. For the same ones again: export SEED={seed}", flush=True)


def write_code(libc, pid, memory, data, place):
    """Write into pages that the other process may only read and run, while it's stopped. `memory` is its /proc/<pid>/mem.

    Writing to that file is quick, and it works on most computers. But Linux can be told not to let anybody write to such pages that way (proc_mem.force_override=never), and then only a debugger's own way is left. That one
    does eight bytes at a time, so it leaves out what's there already. Either way, this looks in the end if everything arrived."""
    data = bytes(data)
    try:
        os.pwrite(memory, data, place)
    except OSError as e:
        if e.errno != errno.EIO:
            raise
        poke(libc, pid, memory, data, place)
    if os.pread(memory, len(data), place) != data:
        sys.exit("The code didn't arrive in the other process.")


def poke(libc, pid, memory, data, place):
    """Write like a debugger does."""
    there = os.pread(memory, len(data), place)
    for page in range(0, len(data), 4096):
        if data[page:page + 4096] == there[page:page + 4096]:
            continue
        for at in range(page, min(page + 4096, len(data)), 64):
            new = data[at:at + 64]
            if new == there[at:at + 64]:
                continue
            for i, (word,) in enumerate(struct.iter_unpack("<Q", new)):
                if libc.ptrace(POKE, pid, place + at + 8 * i, word) != 0:
                    sys.exit("The code can't be put into the other process.")
