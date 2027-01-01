#!/usr/bin/env python3
"""Is our description of WebAssembly right?

It compares what Lean says with real engines: the ones in Chrome, Firefox and Safari, as far as this computer has them. Chrome's is also in Node, and Safari's comes with Linux as a program called jsc. An engine can't be
stopped after one instruction. So a function gets the whole state as its arguments, does one instruction, and gives the whole state back. Then come whole modules, made at random. After each run, every byte of memory gets
compared too. It also asks each engine which modules it takes, how deep calls can go, and if a function that calls itself at the end can go on forever. And it asks LLVM whether it reads the same bytes as the same
instruction. This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/chips/CasesWasm.lean | scripts/chips/compare_wasm.py      (with --all, it's an error if one of the three isn't on this computer)
"""
import collections
import concurrent.futures
import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading

from others import same_numbers

runs, fine, deep, loops, raw, limits = [], [], [], [], [], []
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "seed":
        same_numbers(*parts)
    elif kind == "run":
        what, code, args, pages, answers, boxes = parts
        boxes = [int(n) for n in boxes.split()]
        runs.append((what, code, args.split(), int(pages), answers if answers == "stop" else answers.split(), dict(zip(boxes[::2], boxes[1::2]))))
    elif kind == "fine":
        fine.append((parts[0], *(part == "1" for part in parts[1:])))
    elif kind == "deep":
        deep.append((parts[0], int(parts[1]), int(parts[2])))
    elif kind == "loop":
        loops.append((parts[0], parts[1].split(), parts[2].split()))
    elif kind == "limits":
        limits = [int(n) for n in parts[0].split()]
    elif kind == "bytes":
        raw.append((bytes.fromhex(parts[0]), parts[1]))
if not (fine and limits):
    sys.exit("The cases from Lean are missing.")

SCRIPT = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "engine_wasm.js")).read()
CASES = {"runs": [[code, args, pages] for _, code, args, pages, *_ in runs], "fine": [code for code, *_ in fine], "deep": [[code, gets] for code, gets, _ in deep], "loops": [[code, args] for code, args, _ in loops], "limits": limits}
HERE = tempfile.TemporaryDirectory()


def said(*command):
    try:
        return subprocess.run(command, capture_output=True, text=True, timeout=60).stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        return ""


def shell(name, say, *command):
    """An engine that runs a file. It gets the cases in front of the script, and prints what happened."""
    path = os.path.join(HERE.name, re.sub(r"\W", "_", name) + ".js")
    with open(path, "w") as f:
        f.write(f"const cases = {json.dumps(CASES)};\n{SCRIPT}\n{say}(JSON.stringify(work(cases)));\n")
    try:
        done = subprocess.run([*command, path], capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        sys.exit(f"{name} is still running after ten minutes.")
    if done.returncode != 0:
        sys.exit(f"{name} didn't get through:\n{(done.stdout[-500:] + done.stderr)[-1500:]}")
    return json.loads(done.stdout)


def browser(name, *command):
    """A browser without a window. It opens a page from here that does everything twice, by itself and in a worker, and sends back what happened."""
    page = f"""<!doctype html><script>const script = {json.dumps(SCRIPT)};
const tell = what => fetch("/done", {{ method: "POST", body: JSON.stringify(what) }});
(async () => {{ try {{
  const cases = await (await fetch("/cases")).json();
  const work = new Function(script + "; return work")();
  const here = work(cases);
  const worker = new Worker(URL.createObjectURL(new Blob([script + "; onmessage = e => postMessage(work(e.data))"])));
  worker.onmessage = e => tell({{ here, worker: e.data }});
  worker.onerror = e => tell({{ error: "in the worker: " + e.message }});
  worker.postMessage(cases);
}} catch (e) {{ tell({{ error: String(e) }}); }} }})()</script>""".replace("</script>\"", "<\\/script>\"").encode()
    done, got = threading.Event(), {}

    class Pages(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            body = {"/": page, "/cases": json.dumps(CASES).encode()}.get(self.path)
            self.send_response(200 if body else 404)
            self.send_header("Content-Type", "text/html" if self.path == "/" else "application/json")
            self.end_headers()
            self.wfile.write(body or b"")

        def do_POST(self):
            got.update(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(200)
            self.end_headers()
            done.set()

        def log_message(self, *_):
            pass

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Pages)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    profile = tempfile.mkdtemp(dir=HERE.name)
    program = subprocess.Popen([part.replace("PROFILE", profile) for part in command] + [f"http://127.0.0.1:{server.server_port}/"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if not done.wait(600) or "error" in got:
        program.kill()
        sys.exit(f"{name} didn't get through: {got.get('error', 'it said nothing for ten minutes')}")
    program.kill()
    program.wait()
    server.shutdown()
    return got["here"], got["worker"]


# Each engine with its name, what it does, and how much room for calls we give it, if we decide that. Chrome's and Safari's engines have two or three ways to run code, and pick one by how often it runs. So they also run
# with only one of them.
node, jsc, chrome, firefox = (next(filter(None, map(shutil.which, names)), None) for names in (("node",), ("jsc",), ("google-chrome", "chromium", "chrome"), ("firefox",)))
engines = {}
if node and "true" in said(node, "-p", "BigInt === undefined || !!WebAssembly"):
    v8 = f"Chrome's engine in Node (V8 {said(node, '-p', 'process.versions.v8')})"
    for how, *flags in (("",), (", first compiler only", "--liftoff-only"), (", second compiler only", "--no-liftoff")):
        engines[v8 + how] = 984 * 1024, lambda flags=flags, name=v8 + how: shell(name, "console.log", node, "--stack-size=984", *flags)
if jsc:
    version = said("dpkg-query", "-W", "-f", "${Version}", "libjavascriptcoregtk-bin").split("-")[0]
    safari = f"Safari's engine (JavaScriptCore from WebKitGTK {version or 'of an unknown version'})"
    for how, *flags in (("",), (", without compiling", "--useBBQJIT=0", "--useOMGJIT=0"), (", first compiler only", "--useWasmIPInt=0", "--useOMGJIT=0")):
        engines[safari + how] = 5 * 1024 * 1024, lambda flags=flags, name=safari + how: shell(name, "print", jsc, f"--maxPerThreadStackUsage={5 * 1024 * 1024}", *flags)
if chrome:
    name = said(chrome, "--version")
    engines[name] = None, lambda name=name: browser(name, chrome, "--headless=new", "--no-sandbox", "--disable-gpu", "--no-first-run", "--user-data-dir=PROFILE")
if firefox:
    name = said(firefox, "--version")
    engines[name] = None, lambda name=name: browser(name, firefox, "--headless", "--no-remote", "--profile", "PROFILE")
missing = [name for name, found in (("Chrome's", node or chrome), ("Firefox's", firefox), ("Safari's", jsc)) if not found]
if not engines:
    sys.exit("There's no engine on this computer.")


def before(a):
    return (a * 7 + a // 256 * 13 + 5) % 256


def compare(name, got):
    """Hold everything that an engine did against what Lean says. This gives back how much room for calls it has at least, by our count."""
    if {k: len(v) for k, v in got.items()} != {**{k: len(v) for k, v in CASES.items()}, "limits": 4}:
        sys.exit(f"{name} left something out.")
    for (what, code, args, pages, answers, boxes), (theirs, changed) in zip(runs, got["runs"]):
        want = {a: b for a, b in boxes.items() if b != before(a)}
        if theirs != answers or dict(changed) != want:
            sys.exit(f"{name} disagrees about {what} with {args} and {pages} pages of memory: Lean says {answers} and {want}, and the engine {theirs} and {dict(changed)}. The module: {code}")
    lax = 0
    for (code, ours, selects, never_runs), theirs in zip(fine, got["fine"]):
        # Two times, an engine may take more than we say, and never less. We only have `select` for long numbers. And Safari's engine doesn't check all of the code after a `return`, where nothing ever gets.
        if theirs and not ours and never_runs and "Safari" in name:
            lax += 1
        elif ours != theirs and not (selects and theirs):
            sys.exit(f"{name} {'takes' if theirs else 'refuses'} this module, and Lean says the opposite: {code}")
    for (code, args, answers), (theirs, _) in zip(loops, got["loops"]):
        if theirs != answers:
            sys.exit(f"{name} disagrees about a long loop: Lean's rule gives {answers}, and the engine {theirs}.")
    if got["limits"] != [True, False, True, False]:
        sys.exit(f"{name} has other limits for the size of a function and for how many there are.")
    return min(depth * cost for (*_, cost), depth in zip(deep, got["deep"])) if deep else 0, lax


with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
    for name, (room, future) in [(name, (room, pool.submit(go))) for name, (room, go) in engines.items()]:
        got = future.result()
        for where, got in ((("", got),) if room else ((" on a page", got[0]), (" in a worker", got[1]))):
            has, lax = compare(name + where, got)
            # Lean writes all of these down. One is missing only if our description is wrong, and most of the time an engine has disagreed by now.
            if len(runs) < 2950 or not (deep and loops and raw):
                sys.exit("Some of the cases from Lean are missing.")
            if has < (room or 500_000):
                sys.exit(f"{name}{where} needs more room for a call than we say: by our count, only {has} bytes of {room or 500_000} were enough.")
            print(f"{name}{where} agrees, and has room for calls of {has:,} bytes by our count{f', where it really has {room:,}' if room else ''}. A loop of 100,000,000 rounds took {max(ms for _, ms in got['loops'])} ms."
                  + (f" It takes {lax} modules with something wrong after a `return`, which the specification refuses." if lax else ""))
kinds = collections.Counter(what for what, *_ in runs)
print(f"That's {len(runs)} runs ({', '.join(f'{n} {what}' for what, n in kinds.items())}), of which {sum(r[4] == 'stop' for r in runs)} stop halfway, and {len(fine)} modules, of which {sum(ours for _, ours, *_ in fine)} are fine.")
if missing:
    (sys.exit if "--all" in sys.argv else print)(f"{' and '.join(missing)} engine isn't on this computer.")

# Which instruction is it? LLVM reads what our decoder accepts as the same instruction, and the other way around. A number in front of each case, as an instruction that isn't ours, says which case it is.
# After the bytes of a case, there are only zeros.
tried = list(dict.fromkeys((code, text) for code, text in raw if not text.split(" ")[1:2] == ["locals"]))
lines, FAR = [], 2 ** 30
for i, (code, text) in enumerate(tried):
    lines += [b"\x41" + bytes((FAR + i >> s & 127) | (128 if s < 28 else 0) for s in (0, 7, 14, 21, 28)), (code + bytes(12))[:int(text.split(" ")[0]) if text else None]]
listing = subprocess.run(["llvm-mc", "-triple=wasm32", "-mattr=+tail-call", "-disassemble", "-show-encoding"], capture_output=True, text=True, input="\n".join("[" + " ".join(f"{b:#04x}" for b in line) + "]" for line in lines))
wrong = {int(n) for n in re.findall(r"^<stdin>:(\d+):", listing.stderr, re.M)}
read, at = [[] for _ in tried], -1
for line in listing.stdout.splitlines():
    text, _, code = line.partition("#")
    text = re.sub(r"^\w+\.select$", "select", " ".join(text.split()))
    if text == f"i32.const {FAR + at + 1}":
        at += 1
    elif text and at >= 0:
        read[at].append((text, bytes(int(b, 16) for b in re.findall(r"0x[0-9a-f]{2}", code))))
OURS = re.compile(r"(local\.(get|set|tee) \d+|i64\.const -?\d+|i64\.(add|sub|mul|div_u|rem_u|and|or|xor|shl|shr_u|eq|lt_u)|select|i32\.wrap_i64|i64\.extend_i32_u|i64\.(load8_u|load|store8|store) \d+|if|end|return)$")
if at != len(tried) - 1:
    sys.exit("LLVM left something out.")
accepted = 0
for i, ((code, text), theirs) in enumerate(zip(tried, read)):
    if text:
        accepted += 1
        if [t for t, _ in theirs] != [text.split(" ", 1)[1]] or 2 * i + 2 in wrong:
            sys.exit(f"LLVM reads {code.hex()} as {theirs}, and Lean as '{text}'.")
    # LLVM also takes numbers that are longer than they have to be, and some that are too big. What it writes itself is as short as it can be, like ours. Only the number of a function is always five bytes long here.
    elif theirs and OURS.match(theirs[0][0]) and (code + bytes(12)).startswith(theirs[0][1]) and (theirs[0][0].startswith("i64.const") or int(theirs[0][0].partition(" ")[2] or 0) < 2 ** 32):
        sys.exit(f"LLVM reads {code.hex()} as '{theirs[0][0]}', and Lean says that it isn't one of ours.")
print(f"{len(tried)} rows of bytes, of which {accepted} are one of our instructions: LLVM reads them the same way.")
