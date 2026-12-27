/* The map's window to the browser. The map itself is map.wasm, made from map/src: it decides what shows, where everything goes and what a click hits, and hands back lists of lines and letters.
   This file loads it, gives it what fingers, mouse and keys do, and passes its lists on to the graphics chip. */

const PEN = '"Caveat Brush","Shantell Sans","Comic Sans MS",cursive', SANS = '"Shantell Sans","Comic Sans MS",system-ui,sans-serif', MONO = '"JetBrains Mono",ui-monospace,Consolas,Menlo,monospace';
/* In the order of map/src/text.rs: names, small lines, code, headings, numbers, the note. */
const FONTS = [['600', SANS], ['500', SANS], ['500', MONO], ['400', PEN], ['700', SANS], ['400', PEN]];
/* In the order of `Inks` in map/src/board.rs. */
const INKS = ['--bg', '--ink', '--soft', '--line', '--blue', '--green', '--red', '--orange', '--sticky', '--note'];

/* A piece of a line with round ends, or a filled box. One pixel at the edge is half see-through, so it's smooth. */
const LINES = [`#version 300 es
layout(location=0) in vec4 ends; layout(location=1) in float thick; layout(location=2) in vec4 color;
uniform vec2 screen; uniform vec3 place;
out vec2 at; flat out vec3 size; flat out vec4 ink;
void main(){
 vec2 a=ends.xy*place.x+place.yz, b=ends.zw*place.x+place.yz, corner=vec2(gl_VertexID&1,gl_VertexID>>1)*2.-1.;
 float r=max(abs(thick)*place.x,.5), far=distance(a,b), half_=far/2.;
 vec2 way=far>1e-4?(b-a)/far:vec2(1,0);
 at=corner*vec2(half_+r+1.,r+1.);
 size=vec3(half_,r,thick<0.?1.:0.);
 ink=vec4(color.rgb,1.)*color.a*min(1.,abs(thick)*place.x/.5*.75+.25);
 vec2 p=(a+b)/2.+way*at.x+vec2(-way.y,way.x)*at.y;
 gl_Position=vec4(p/screen*vec2(2,-2)+vec2(-1,1),0,1);
}`, `#version 300 es
precision highp float;
in vec2 at; flat in vec3 size; flat in vec4 ink; out vec4 color;
void main(){
 float x=abs(at.x)-size.x;
 float d=size.z>0.?max(x,abs(at.y)-size.y):length(vec2(max(x,0.),at.y))-size.y;
 color=ink*clamp(.5-d,0.,1.);
}`];
/* The faint links: as thin as the screen can draw them. */
const FAINT = [`#version 300 es
layout(location=0) in vec2 end; uniform vec2 screen; uniform vec3 place;
void main(){ gl_Position=vec4((end*place.x+place.yz)/screen*vec2(2,-2)+vec2(-1,1),0,1); }`, `#version 300 es
precision mediump float;
uniform vec4 ink; out vec4 color;
void main(){ color=vec4(ink.rgb,1)*ink.a; }`];
const LETTERS = [`#version 300 es
layout(location=0) in vec2 spot; layout(location=1) in vec2 size; layout(location=2) in vec2 from; layout(location=3) in vec4 color;
uniform vec2 screen; uniform vec3 place; uniform vec2 sheet;
out vec2 at; flat out vec4 ink;
void main(){
 vec2 corner=vec2(gl_VertexID&1,gl_VertexID>>1);
 at=(from+corner*size)/sheet; ink=vec4(color.rgb,1.)*color.a;
 vec2 p=(spot+corner*size)*place.x+place.yz;
 gl_Position=vec4(p/screen*vec2(2,-2)+vec2(-1,1),0,1);
}`, `#version 300 es
precision highp float;
uniform sampler2D letters; in vec2 at; flat in vec4 ink; out vec4 color;
void main(){ color=ink*texture(letters,at).r; }`];

/** Everything that draws: `paint` puts one picture on the canvas. */
function painter(canvas) {
  const gl = canvas.getContext('webgl2', { antialias: false, alpha: true });
  if (!gl) throw new Error('This browser has no WebGL 2.');
  const program = sources => {
    const p = gl.createProgram();
    sources.forEach((s, i) => {
      const x = gl.createShader(i ? gl.FRAGMENT_SHADER : gl.VERTEX_SHADER);
      gl.shaderSource(x, s); gl.compileShader(x); gl.attachShader(p, x);
      if (!gl.getShaderParameter(x, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(x));
    });
    gl.linkProgram(p);
    return { p, screen: gl.getUniformLocation(p, 'screen'), place: gl.getUniformLocation(p, 'place'), sheet: gl.getUniformLocation(p, 'sheet'), ink: gl.getUniformLocation(p, 'ink') };
  };
  /* Each list gets a buffer. `parts` says what's in one entry: how many numbers, their type, and where they start. */
  const list = (bytes, parts) => {
    const all = gl.createVertexArray(), buffer = gl.createBuffer();
    gl.bindVertexArray(all); gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    parts.forEach(([n, type, at], i) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, type, type == gl.UNSIGNED_BYTE, bytes, at); if (bytes > 8) gl.vertexAttribDivisor(i, 1); });
    return { all, buffer, bytes, n: 0 };
  };
  let faint, lines, letters, lists, texture, sheet = [1, 1];
  const setup = () => {
    faint = program(FAINT); lines = program(LINES); letters = program(LETTERS);
    const line = () => list(24, [[4, gl.FLOAT, 0], [1, gl.FLOAT, 16], [4, gl.UNSIGNED_BYTE, 20]]);
    lists = [list(8, [[2, gl.FLOAT, 0]]), line(), line(), line(), list(20, [[2, gl.FLOAT, 0], [2, gl.UNSIGNED_SHORT, 8], [2, gl.UNSIGNED_SHORT, 12], [4, gl.UNSIGNED_BYTE, 16]])];
    texture = gl.createTexture();
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  };
  setup();
  return {
    gl, setup,
    letters(from) {
      sheet = [from.width, from.height];
      gl.bindTexture(gl.TEXTURE_2D, texture);
      gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.R8, gl.RED, gl.UNSIGNED_BYTE, from);
      for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
    },
    fill(i, bytes) { const l = lists[i]; l.n = bytes.length / l.bytes; gl.bindBuffer(gl.ARRAY_BUFFER, l.buffer); gl.bufferData(gl.ARRAY_BUFFER, bytes, gl.DYNAMIC_DRAW); },
    paint(scale, x, y, ratio, ...ink) {
      const { width: w, height: h } = canvas;
      gl.viewport(0, 0, w, h); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
      if (lists[0].n) { gl.useProgram(faint.p); gl.uniform2f(faint.screen, w, h); gl.uniform3f(faint.place, scale, x, y); gl.uniform4f(faint.ink, ...ink); gl.bindVertexArray(lists[0].all); gl.drawArrays(gl.LINES, 0, lists[0].n); }
      gl.useProgram(lines.p); gl.uniform2f(lines.screen, w, h); gl.uniform3f(lines.place, scale, x, y);
      for (const l of lists.slice(1, 4)) if (l.n) { gl.bindVertexArray(l.all); gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, l.n); }
      const l = lists[4];
      if (!l.n || !ratio) return;
      gl.useProgram(letters.p); gl.uniform2f(letters.screen, w, h); gl.uniform3f(letters.place, ratio, x, y); gl.uniform2f(letters.sheet, ...sheet);
      gl.bindVertexArray(l.all); gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, l.n);
    },
  };
}

/** The graph as bytes, the way `read` in map/src/lib.rs takes it. */
function pack({ start, note, nodes, links }) {
  const parts = [], words = new TextEncoder(), number = n => parts.push(new Uint8Array(new Uint32Array([n]).buffer)), text = s => { const b = words.encode(s); number(b.length); parts.push(b); };
  number(start.length); start.forEach(number);
  number(note.length); note.forEach(text);
  number(nodes.length); for (const n of nodes) { number(n.look | (n.idea ? 256 : 0) | n.state << 16); text(n.name); text(n.small); }
  number(links.length); parts.push(new Uint8Array(new Uint32Array(links.flat()).buffer));
  const all = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0; for (const p of parts) { all.set(p, at); at += p.length; }
  return all;
}

/**
 * Open the map on a canvas. `graph` is { start, note, nodes: [{ name, small, look, idea, state }], links: [[from, to, by hand or not]] }.
 * `free` says which part of the canvas nothing covers, as [x, y, width, height]. `on` hears about it when something gets opened, folded or pointed at.
 */
export async function open(canvas, graph, free, on) {
  const file = fetch(new URL('map.wasm', import.meta.url), { cache: 'no-cache' }).then(r => { if (!r.ok) throw new Error('map.wasm: ' + r.status); return r.arrayBuffer(); });
  let paint = painter(canvas), map, stopped = false, asked = 0;

  /* The letters: the browser draws each one, white on black, and only how white it is gets used. */
  const paper = document.createElement('canvas'), pen = paper.getContext('2d', { alpha: false });
  let font = '';
  const use = (i, pixels) => { const f = `${FONTS[i][0]} ${pixels}px ${FONTS[i][1]}`; if (f != font) pen.font = font = f; };
  const char = String.fromCodePoint;
  const imports = { map: {
    measure(i, a, b) { use(i, 100); return pen.measureText(b ? char(a, b) : char(a)).width; },
    letter(i, a, pixels, x, y) { use(i, pixels); pen.fillText(char(a), x, y); },
    sheet(w, h, done) { if (done) return paint.letters(paper); paper.width = w; paper.height = h; font = ''; pen.fillStyle = '#fff'; pen.textBaseline = 'alphabetic'; },
  } };
  const { instance } = await WebAssembly.instantiate(await file, imports);
  const raw = instance.exports;

  /* If anything in it ever breaks, the page shows its list instead. */
  const call = new Proxy({}, { get: (_, name) => (...a) => { if (stopped) return 0; try { return raw[name](...a); } catch (e) { stopped = true; console.error(e); on.broken(); return 0; } } });
  const send = bytes => { const at = call.room(bytes.length); if (!stopped) new Uint8Array(raw.memory.buffer).set(bytes, at); };
  const NEWS = [, 'board', 'open', 'move', 'over', 'nothing', 'fold'];
  const hear = () => { for (let n; (n = call.news());) on[NEWS[n & 15]](n >>> 8, n >> 4 & 15); };
  const wake = () => { if (!asked && !stopped) asked = requestAnimationFrame(draw); };
  function draw() {
    asked = 0;
    if (!canvas.width || !canvas.clientWidth || paint.gl.isContextLost()) return;
    const at = call.picture(performance.now());
    if (stopped) return;
    const bits = new Uint32Array(raw.memory.buffer, at, 11), place = new Float32Array(raw.memory.buffer, at + 44, 8);
    const fresh = bits[0];
    for (let i = 0; i < 5; i++) if (fresh & 1 || i == 2 && fresh & 2) paint.fill(i, new Uint8Array(raw.memory.buffer, bits[1 + 2 * i], bits[2 + 2 * i] * [16, 24, 24, 24, 20][i]));
    paint.paint(...place);
    if (fresh & 4) wake();
  }
  const act = name => (...a) => { const r = call[name](...a); hear(); wake(); return r; };

  // ---- size and colors
  const coarse = matchMedia('(pointer:coarse)'), calm = matchMedia('(prefers-reduced-motion:reduce)');
  let real = null;
  const resize = () => {
    const w = canvas.clientWidth, h = canvas.clientHeight;
    if (!w || !h) return;
    const ratio = devicePixelRatio || 1, [rw, rh] = real && Math.abs(real[0] - w * ratio) < 2 ? real : [Math.round(w * ratio), Math.round(h * ratio)];
    if (canvas.width != rw || canvas.height != rh) { canvas.width = rw; canvas.height = rh; }
    call.resize(w, h, ratio, ...free(w, h), coarse.matches ? 1 : 0, calm.matches ? 1 : 0);
    // Right away, because a canvas with a new size is empty.
    cancelAnimationFrame(asked); draw();
  };
  const probe = document.createElement('i'); probe.hidden = true; canvas.after(probe);
  const look = () => {
    const bytes = INKS.flatMap(name => { probe.style.color = `var(${name})`; const c = getComputedStyle(probe).color.match(/[\d.]+/g).slice(0, 3).map(Number); return [...c, 255]; });
    send(new Uint8Array(bytes)); act('look')();
  };
  canvas.addEventListener('webglcontextlost', e => e.preventDefault());
  canvas.addEventListener('webglcontextrestored', () => { paint.setup(); look(); });

  // ---- fingers, mouse and wheel
  const spot = e => { const b = canvas.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top]; }, now = () => performance.now();
  canvas.addEventListener('pointerdown', e => { if (e.button) return; canvas.setPointerCapture(e.pointerId); act('press')(e.pointerId, ...spot(e), now()); });
  canvas.addEventListener('pointermove', e => { if (e.pointerType != 'mouse' && !canvas.hasPointerCapture(e.pointerId)) return; if (call.moved(e.pointerId, ...spot(e), now())) { hear(); wake(); } canvas.classList.toggle('drag', e.buttons == 1); });
  canvas.addEventListener('pointerup', e => { canvas.classList.remove('drag'); act('release')(e.pointerId, now(), 0); });
  canvas.addEventListener('pointercancel', e => { canvas.classList.remove('drag'); act('release')(e.pointerId, now(), 1); });
  canvas.addEventListener('pointerleave', () => act('leave')());
  // A mouse wheel zooms. Two fingers on a trackpad move the board, and pinching there comes as a wheel with Ctrl. How a scroll starts tells which one it is.
  let mouse = false, turned = 0;
  canvas.addEventListener('wheel', e => {
    e.preventDefault();
    const line = e.deltaMode == 1 ? 33 : e.deltaMode == 2 ? 400 : 1, x = e.deltaX * line, t = now(), notch = !e.deltaMode && e.wheelDeltaY && e.wheelDeltaY % 120 == 0 && Math.abs(e.wheelDeltaY + 3 * e.deltaY) > 1;
    if (t - turned > 220) mouse = e.deltaMode > 0 || notch || !e.deltaX && Math.abs(e.deltaY) >= 50;
    // A Mac makes the first notch of a wheel tiny, so go by the notches where the browser tells them.
    const y = mouse && notch ? -e.wheelDeltaY / 1.2 : e.deltaY * line;
    turned = t;
    if (e.ctrlKey || e.metaKey) act('zoom')(Math.exp(-Math.max(-60, Math.min(60, y)) * .01), ...spot(e), 0);
    else if (mouse && !e.shiftKey) act('zoom')(Math.exp(-Math.max(-240, Math.min(240, y)) * .0022), ...spot(e), 1);
    else act('pan')(e.shiftKey && !x ? y : x, e.shiftKey && !x ? 0 : y);
  }, { passive: false });
  // Safari on a Mac has its own events for pinching.
  let pinch = 1;
  canvas.addEventListener('gesturestart', e => { e.preventDefault(); pinch = 1; });
  canvas.addEventListener('gesturechange', e => { e.preventDefault(); if (!coarse.matches) act('zoom')(e.scale / pinch, ...spot(e), 0); pinch = e.scale; });

  // ---- keys
  const KEYS = { ArrowLeft: 1, ArrowRight: 2, ArrowUp: 3, ArrowDown: 4, Enter: 5, ' ': 6, Home: 8 }, PAN = { ArrowLeft: [-90, 0], ArrowRight: [90, 0], ArrowUp: [0, -90], ArrowDown: [0, 90] };
  canvas.addEventListener('keydown', e => {
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    const k = e.key;
    if (e.shiftKey && PAN[k]) act('pan')(...PAN[k]);
    else if (KEYS[k]) act('key')(k == ' ' && e.shiftKey ? 7 : KEYS[k], now());
    else if (k == '+' || k == '=') act('zoom_step')(1.35);
    else if (k == '-' || k == '_') act('zoom_step')(1 / 1.35);
    else if (k == '0') act('fit')();
    else return;
    e.preventDefault();
  });

  // ---- off it goes
  const load = () => Promise.all(FONTS.map(([weight, name]) => document.fonts.load(`${weight} 20px ${name}`, 'Aa')));
  await Promise.race([load(), new Promise(r => setTimeout(r, 2500))]).catch(() => {});
  send(pack(graph)); call.load(); look();
  document.fonts.addEventListener('loadingdone', look);
  matchMedia('(prefers-color-scheme:dark)').addEventListener('change', look);
  new MutationObserver(look).observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  const size = new ResizeObserver(([e]) => { const d = e.devicePixelContentBoxSize?.[0]; real = d ? [d.inlineSize, d.blockSize] : null; resize(); });
  try { size.observe(canvas, { box: 'device-pixel-content-box' }); } catch { size.observe(canvas); }
  resize();
  if (stopped) throw new Error('The map stopped.');
  return { resize, about: (dir, k) => call.about(dir, k), mask: () => call.mask(), ...Object.fromEntries(['go', 'show', 'fit', 'everything', 'start_over', 'filter', 'zoom_step'].map(n => [n, act(n)])) };
}
