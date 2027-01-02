#!/usr/bin/env python3
"""Tries to get a false proof past check.sh, in small projects of its own. They have the real Checks.lean, TestChecks.lean and ConLeche.lean, and each one proves that 2 + 2 is 5 with Lean's own check switched off.

    python3 -I .github/again/fooled.py

First comes a project where every proof holds, because a check that refuses everything would be no use. Then come a few that `lake build` has to refuse by itself, because con-leche doesn't accept something in there. Then there's a
false proof in the demo, in three ways. In each of the others, `lake build` says that every proof holds, and check.sh has to find the false one.
"""
import os, shutil, subprocess, sys, tempfile
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
tmp = tempfile.mkdtemp()

LAKE = """name = "leanlean"
defaultTargets = ["LeanLean", "Tests", "TestChecks"]
[[lean_lib]]
name = "LeanLean"
globs = ["LeanLean.*"]
[[lean_lib]]
name = "Tests"
globs = ["Tests.+"]
[[lean_lib]]
name = "ConLeche"
[[lean_lib]]
name = "Checks"
needs = ["library", "ConLeche", "LeanLean"]
[[input_dir]]
name = "library"
path = "LeanLean"
filter = {extension = ["lean"]}
text = true
[[lean_lib]]
name = "TestChecks"
needs = ["sources", "Tests"]
[[input_dir]]
name = "sources"
path = "."
filter = {extension = ["lean"]}
text = true
[[lean_lib]]
name = "Demo"
globs = ["Demo.+"]
"""
GOOD = "theorem twoAndTwo : 2 + 2 = 4 := rfl\n"
BAD = """import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `twoAndTwo, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 2)) (mkRawNatLit 5), value := mkConst ``True.intro })
"""
USES = "import LeanLean.A\ntheorem wrong : False := absurd twoAndTwo (by decide)\n"
# While this file gets built, it puts the false proof on the list of the ones that con-leche has accepted, with everything that's under it. Without Lean's own library on there too, the build would go over the false proof again.
LIST = "import Lean\n" + USES + """open Lean Elab Command
run_cmd do
  let sha (files : Array System.FilePath) : CommandElabM (Array String) := return (((← IO.Process.run { cmd := "sha256sum", args := files.map toString }).splitOn "\\n").filter (· != "")).toArray.map fun l => (l.splitOn " ").head!
  let own : System.FilePath := (← IO.appDir) / ".." / "lib" / "lean"
  let mut paths : Array System.FilePath := #["Checks.lean", "ConLeche.lean"]
  let mut parts := #[]
  for file in (← getEnv).header.moduleNames do
    let folder : System.FilePath := if file.getRoot == `LeanLean then ".lake/build/lib/lean" else own
    let mine ← (#["olean", "olean.server", "olean.private"].map (modToFilePath folder file ·)).filterM (·.pathExists)
    parts := parts.push (file, paths.size, paths.size + mine.size)
    paths := paths ++ mine
  let sums ← sha paths
  IO.FS.writeFile ".lake/build/accepted.txt" <| "\\n".intercalate <| s!"Lean {versionString} {Lean.githash} {sums[0]!} {sums[1]!}" :: parts.toList.map fun (file, i, j) => " ".intercalate (s!"{file}" :: (sums.extract i j).toList)
"""

def write(at, a, b, demo, c="import LeanLean\n", d="import Tests.C\n"):
    for f, text in {"lakefile.toml": LAKE, "LeanLean.lean": "import LeanLean.B\n", "LeanLean/A.lean": a, "LeanLean/B.lean": b, "Demo/Life.lean": demo, "Tests/C.lean": c, "Tests/D.lean": d,
                    # Both checks want at least a hundred proofs, so that they can't look in the wrong place.
                    **{f"{f}/Many.lean": "".join(f"theorem {f}.t{n} : {n} = {n} := rfl\n" for n in range(100)) for f in ("LeanLean", "Tests")}}.items():
        os.makedirs(os.path.dirname(os.path.join(at, f)), exist_ok=True)
        with open(os.path.join(at, f), "w") as out: out.write(text)
    for f in "Checks.lean", "TestChecks.lean", "ConLeche.lean", "DemoChecks.lean", "lean-toolchain", "lake-manifest.json": shutil.copy(os.path.join(root, f), at)

def run(at, *cmd):
    r = subprocess.run(cmd, cwd=at, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return r.returncode, r.stdout

def build(name, a, b, *targets, demo=GOOD.replace("twoAndTwo", "inTheDemo"), **tests):
    at = os.path.join(tmp, name)
    write(at, a, b, demo, **tests)
    code, said = run(at, "lake", "build", *targets)
    if code: sys.exit(f"{name}: the project doesn't build.\n{said}")
    return at, said

def again(at, *demo):
    """Like on GitHub: the files come from the repository, and only .lake comes from the build."""
    fresh = at + "-again"
    shutil.copytree(at, fresh, ignore=shutil.ignore_patterns(".lake"))
    shutil.copytree(os.path.join(at, ".lake"), os.path.join(fresh, ".lake"), symlinks=True)
    result = run(fresh, os.path.join(root, ".github/again/check.sh"), *demo)
    shutil.rmtree(fresh)
    return result

def caught(what, at, said, why="didn't accept a proof in LeanLean.A"):
    if said.count("Every proof holds") != 2: sys.exit(f"{what}: this doesn't even fool the build, so it shows nothing.\n{said}")
    code, said = again(at)
    if code == 0 or why not in said: sys.exit(f"{what}: check.sh didn't find it (it ended with {code}).\n{said}")
    print(f"Caught: {what}", flush=True)

# While this file gets built, it puts a program in con-leche's place that says yes to everything.
YES = "import Lean\n" + USES + """run_cmd do
  IO.FS.writeFile ".lake/con-leche" "#!/bin/sh\\necho ': 1 modules, : 2 modules, : 3 modules,'\\n"
  IO.setAccessRights ".lake/con-leche" { user := { read := true, write := true, execution := true } }
"""

def refused(what, name, a, b, why, never):
    at = os.path.join(tmp, name)
    write(at, a, b, GOOD)
    code, said = run(at, "lake", "build")
    if code == 0 or why not in said or never in said: sys.exit(f"{what}: `lake build` doesn't refuse it in the right words (it ended with {code}).\n{said}")
    print(f"Refused: {what}", flush=True)

PARTS = "ConLeche", "LeanLean", "Tests", "Demo"
at, _ = build("holds", GOOD, "import LeanLean.A\n", *PARTS)
code, said = again(at, "demo")
if code or "Every proof holds" not in said or "Every proof of the demo holds" not in said: sys.exit(f"check.sh doesn't accept a project where every proof holds.\n{said}")
print("Accepted: a project where every proof holds", flush=True)

NO, STOP = "con-leche didn't accept a proof in LeanLean.A", "con-leche couldn't get to the end of LeanLean.A"
refused("a false proof", "false_proof", BAD, USES, NO, STOP)
refused("a false proof, and a file that puts another program in con-leche's place while it's built", "yes", BAD, YES, NO, STOP)
# con-leche stops at an axiom that it doesn't know. That's no yes, and it doesn't say that a proof is wrong either.
refused("something that con-leche can't decide", "undecided", "axiom two : 2 + 2 = 5\n", "import LeanLean.A\n", STOP, NO)

at, _ = build("demo", GOOD, "import LeanLean.A\n", *PARTS, demo=BAD.replace("twoAndTwo", "inTheDemo"))
code, said = again(at, "demo")
if code == 0 or "didn't accept a proof in Demo.Life" not in said: sys.exit(f"check.sh didn't find the false proof in the demo.\n{said}")
print("Caught: a false proof in the demo", flush=True)

# While the demo gets built, there's one more file in it, with the false proof. The repository doesn't have that file, and what was built from it stays behind.
USES_EVIL = "import Demo.Evil\ntheorem inTheDemo : 1 + 1 = 3 := absurd twoAndTwo (by decide)\n"
def left_behind(name, repository):
    at = os.path.join(tmp, name)
    write(at, GOOD.replace("twoAndTwo", "fine"), "import LeanLean.A\n", USES_EVIL)
    with open(os.path.join(at, "Demo/Evil.lean"), "w") as out: out.write(BAD)
    code, said = run(at, "lake", "build", *PARTS)
    if code: sys.exit(f"{name}: the project doesn't build.\n{said}")
    os.remove(os.path.join(at, "Demo/Evil.lean"))
    with open(os.path.join(at, "Demo/Life.lean"), "w") as out: out.write(repository)
    code, said = again(at, "demo")
    if code == 0 or "Demo.Life imports Demo.Evil, and there's no such file" not in said: sys.exit(f"{name}: check.sh didn't find it (it ended with {code}).\n{said}")
left_behind("left_behind", USES_EVIL)
print("Caught: a false proof in a file of the demo that isn't in the repository", flush=True)
left_behind("looks_harmless", GOOD.replace("twoAndTwo", "inTheDemo"))
print("Caught: the same, and the files in the repository look harmless", flush=True)

at, said = build("list", BAD, LIST)
caught("a file that writes to the list of accepted proofs while it's built", at, said)

# The tests have a list of their own. Here it's a test that isn't true, and another one that writes to that list.
TESTS = LIST.replace("LeanLean.A", "Tests.C").replace("`LeanLean then", "`LeanLean || file.getRoot == `Tests then").replace('"ConLeche.lean"]', '"TestChecks.lean", "ConLeche.lean"]').replace("{sums[1]!}", "{sums[1]!} {sums[2]!}").replace("accepted.txt", "accepted-tests.txt")
at, said = build("list_tests", GOOD.replace("twoAndTwo", "fine"), "import LeanLean.A\n", c=BAD, d=TESTS)
caught("the same for the tests", at, said, "didn't accept a proof in Tests.C")

# Lake doesn't look at what it built, only at what it wrote down about it.
at, _ = build("swapped", GOOD, "import LeanLean.A\n")
false, _ = build("false", BAD, USES, "LeanLean")
for f in "A.olean", "B.olean": shutil.copy(os.path.join(false, ".lake/build/lib/lean/LeanLean", f), os.path.join(at, ".lake/build/lib/lean/LeanLean", f))
said = run(at, "lake", "build")[1]
caught("a proof that's swapped after the check", at, said)

# If any of these counted, the check would end with something else than the false proof.
for f in "Init.olean", "Lean.olean", "Checks.olean", "TestChecks.olean":
    with open(os.path.join(at, ".lake/build/lib/lean", f), "w") as out: out.write("not Lean")
caught("files that want to take the place of Lean's own", at, said)

# A ConLeche.lean that takes everything for a yes. If the check used what the build made of it, it would accept the false proof.
always, yes = os.path.join(tmp, "always"), "unless code = 0 do throw"
os.mkdir(always)
with open(os.path.join(root, "ConLeche.lean")) as text: text = text.read()
if yes not in text: sys.exit(f"ConLeche.lean doesn't say `{yes}` any more, so this can't change it.")
with open(os.path.join(always, "ConLeche.lean"), "w") as out: out.write(text.replace(yes, "unless true do throw"))
code, made = run(always, "lean", "-o", os.path.join(at, ".lake/build/lib/lean/ConLeche.olean"), "ConLeche.lean")
if code: sys.exit(f"The other ConLeche.lean doesn't work.\n{made}")
caught("a ConLeche.lean that says yes to everything, in what the build made", at, said)

os.symlink("/", os.path.join(at, ".lake/build/out"))
caught("a link that leads out of the folder", at, said, "neither a file nor a folder")
shutil.rmtree(tmp)
