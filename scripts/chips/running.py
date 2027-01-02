"""Runs the compiled functions, one kind after the other. `compare_x86.py` and `compare_arm.py` both use this, each with a way to call code on its own chip. What the functions should do is in `functions.py`, and `before.py`
says which of them don't have to run again."""
import functools
import json
import os
import sys
import types

import functions
from before import sources
from functions import (BLOCKS, KINDS, SIZE, TALL, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE, check, check_acting, check_algebra, check_defaults, check_fresh, check_handed, check_heap, check_inside, check_kept, check_making, check_refs,
                       check_rows, check_tall, check_values, read_function, read_made)

# The scripts that count for every function.
FILES = ["functions.py", "others.py", "running.py"]


def read_cases():
    """What `CasesX86.lean` or `CasesArm.lean` writes."""
    given = types.SimpleNamespace(found={k: {} for k in KINDS}, formulas=[], lean=[], tries=[], inside=[], file_of={}, seed=None)
    ended = False
    for line in sys.stdin:
        kind, *parts = line.rstrip("\n").split(";")
        if kind == "file":
            given.file_of[parts[0]] = parts[1]
        elif kind == "end":
            ended = True
        elif kind == "seed":
            given.seed = parts[0]
        elif kind == "formula":
            given.formulas.append(tuple(map(read_made, parts)))
        elif kind == "try":
            given.tries.append(tuple(map(json.loads, line.rstrip("\n").split(";", 1)[1].split(";;"))))
        elif kind == "lean":
            given.lean.append(parts)
        elif kind == "inside":
            given.inside.append(parts)
        else:
            read_function(kind, parts, given.found)
    # With only some files, it's fine if there's nothing of a kind.
    if os.environ.get("FILES") and ended and given.seed:
        return given
    if not (given.found["code"] and given.found["heap"] and ended and given.seed):
        sys.exit("Some of the cases from Lean are missing.")
    return given


def run(given, before, without, call, beside, beside_new, memory_at, same_memory, read, on):
    """Everything that isn't known to be right. `memory_at` makes fresh memory at some places, with random bytes in it, and gives back the first one. `read` reads what's really there. The others are as in `functions.py`."""
    found, before.file_of = given.found, given.file_of
    blocks = memory_at((BLOCKS, SIZE))
    now = lambda: read(BLOCKS, SIZE)
    args = without, call, blocks
    more = now, same_memory, on

    functions.SOME = bool(before.files)

    def each(kind, runs, together=False, *rest):
        """`functions.py` only runs the ones in `ONLY`."""
        if before.files and together:
            # These run in one go, and some need others that may not be here now.
            left.extend(n for n in found[kind] if given.file_of.get(n) in before.files)
            return
        todo = before.todo(kind, found[kind], together, *rest)
        functions.ONLY = None if len(todo) == len(found[kind]) and not before.files else todo
        if todo:
            runs()

    left = []
    each("code", lambda: any(n not in TALL for n in functions.only(found["code"])) and check(found["code"], *args, same_memory, on))
    # The ones in `TALL` get another stack, and that comes at the end.
    tall, later = functions.ONLY, before.now
    each("heap", lambda: check_heap(found["heap"], *args, *more), together=True)
    before.fine()
    each("value", lambda: check_values(found["value"], *args, same_memory, on))
    before.fine()
    check_defaults(given.lean)
    each("row", lambda: check_rows(found["row"], *args, same_memory, on))
    before.fine()
    each("make", lambda: check_making(found["make"], *args, *more))
    before.fine()
    check_inside(given.inside)
    each("refs", lambda: check_refs(found["refs"], *args, *more))
    before.fine()
    each("hand", lambda: check_handed(found["hand"], without, call, beside, blocks, *more), together=True)
    before.fine()
    each("act", lambda: check_acting(found["act"], without, call, beside, blocks, *more), together=True)
    before.fine()
    each("new", lambda: check_fresh(found["new"], found["hand"], without, call, beside_new, blocks, *more), True, {n: [stacks, [b.hex() for b in code]] for n, (stacks, *code) in found["hand"].items()})
    before.fine()

    blocks = memory_at((WHOLE, WHOLE_SIZE), (TOWER, TOWER_SIZE))
    call = functools.partial(call, at_=TOWER, size=TOWER_SIZE)
    more = lambda: read(WHOLE, WHOLE_SIZE), same_memory, on
    # Lean's own code says what these should do. So that counts too, with everything that it's made from.
    each("algebra", lambda: check_algebra(found["algebra"], given.formulas, call, blocks, *more), True, sources("Tests.Algebra"))
    before.fine()
    each("kept", lambda: check_kept(found["kept"], given.tries, call, blocks, *more), True, sources("Tests.Exprs", "Tests.NewExprs"))
    before.fine()
    functions.ONLY, before.now = tall, later
    if functions.only(TALL):
        check_tall(found["code"], call, same_memory, on)
    before.fine()
    if left:
        print(f"These only run together with all others of their kind, so `check.py test` without a file has them: {', '.join(left)}.")
    print(before.says())
