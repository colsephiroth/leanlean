// Runs in an engine: node, Safari's `jsc`, or a page in a browser. It tries what `compare_wasm.py` asks for and gives back what happened. It doesn't know what Lean says, so the comparing is all up to the script.

const unhex = s => Uint8Array.from({ length: s.length / 2 }, (_, i) => parseInt(s.substr(2 * i, 2), 16));

// What's in each page of memory at the start. CasesWasm.lean says the same.
const full = 65536, pages_ = new Map();
function before(p) {
  if (!pages_.has(p)) pages_.set(p, Uint8Array.from({ length: full }, (_, i) => { const a = p * full + i; return (a * 7 + Math.floor(a / 256) * 13 + 5) % 256; }));
  return pages_.get(p);
}

/** One run from a fresh start: the answers or how it stopped, and every byte of memory that isn't what it was before. */
function run([hex, args, pages]) {
  const memory = new WebAssembly.Memory({ initial: pages });
  // A memory with all 4 GB is only looked at in its first and its last page.
  const shown = pages > 2 ? [0, pages - 1] : [...Array(pages).keys()];
  for (const p of shown) new Uint8Array(memory.buffer, p * full, full).set(before(p));
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(unhex(hex)), { js: { memory } });
  let answers;
  try {
    const got = exports.run(...args.map(BigInt));
    answers = (got === undefined ? [] : typeof got === "bigint" ? [got] : [...got]).map(x => BigInt.asUintN(64, x).toString());
  } catch (e) { answers = e instanceof WebAssembly.RuntimeError ? "stop" : "another error: " + e; }
  const boxes = [];
  for (const p of shown) {
    const now = new Uint32Array(memory.buffer, p * full, full / 4), then = new Uint32Array(before(p).buffer);
    for (let i = 0; i < full / 4; i++) if (now[i] !== then[i]) {
      const bytes = new Uint8Array(memory.buffer, p * full + 4 * i, 4);
      for (let k = 0; k < 4; k++) if (bytes[k] !== before(p)[4 * i + k]) boxes.push([p * full + 4 * i + k, bytes[k]]);
    }
  }
  return [answers, boxes];
}

/** How many calls fit inside of each other: first when the code is new, and then when it has run so often that the engine has made it faster. The smaller of the two counts. */
function deep([hex, gets]) {
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(unhex(hex)), { js: { memory: new WebAssembly.Memory({ initial: 0 }) } });
  const more = Array(gets - 1).fill(5n), fits = n => {
    try { exports.run(BigInt(n), ...more); return true; } catch (e) {
      // Firefox has an error of its own for this.
      if (e instanceof RangeError || e.name === "InternalError") return false;
      throw e;
    }
  };
  const most = () => {
    let low = 0, high = 1;
    while (high < 1e6 && fits(high)) [low, high] = [high, 2 * high];
    while (high - low > 1) { const n = (low + high) >> 1; if (fits(n)) low = n; else high = n; }
    return low;
  };
  const fresh = most();
  for (let end = Date.now() + 30; Date.now() < end;) fits(Math.min(fresh >> 1, 1000));
  return Math.min(fresh, most());
}

function loop([hex, args]) {
  const began = Date.now(), answers = run([hex, args, 0])[0];
  return [answers, Date.now() - began];
}

/**
 * The two largest things that an engine has to take, and one that's a bit larger than each: the code of one function, and how many functions there are. Lean would take too long to write these files down. So this makes
 * them, and it doesn't check anything else.
 */
function limits([longest, most]) {
  const five = n => [n & 127 | 128, n >> 7 & 127 | 128, n >> 14 & 127 | 128, n >> 21 & 127 | 128, n >> 28];
  const file = parts => { const all = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); let at = 0; for (const p of parts) { all.set(p, at); at += p.length; } return all; };
  const front = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0];
  // The code is a row of `nop`s, which nothing else here uses.
  const size = n => file([front, [3, 2, 1, 0, 10], five(n + 6), [1], five(n), [0], new Uint8Array(n - 2).fill(1), [0x0b]]);
  const functions = n => file([front, [3], five(n + 5), five(n), new Uint8Array(n), [10], five(3 * n + 5), five(n), Uint8Array.from({ length: 3 * n }, (_, i) => [2, 0, 0x0b][i % 3])]);
  return [size(longest), size(longest + 1), functions(most), functions(most + 1)].map(file => WebAssembly.validate(file));
}

function work(cases) {
  return {
    runs: cases.runs.map(run),
    fine: cases.fine.map(hex => WebAssembly.validate(unhex(hex))),
    deep: cases.deep.map(deep),
    loops: cases.loops.map(loop),
    limits: limits(cases.limits),
  };
}
