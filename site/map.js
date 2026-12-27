/* The map's window to the browser. The map itself is map.wasm, made from map/src: it decides what shows, where everything goes and what a click hits, and hands back lists of lines and letters.
   This file loads it, gives it what fingers, mouse and keys do, and passes its lists on to the graphics chip. */

const PEN = '"Caveat Brush","Shantell Sans","Comic Sans MS",cursive', SANS = '"Shantell Sans","Comic Sans MS",system-ui,sans-serif', MONO = '"JetBrains Mono",ui-monospace,Consolas,Menlo,monospace';
/* In the order of map/src/text.rs: names, small lines, code, headings, numbers, the note. */
const FONTS = [['600', SANS], ['500', SANS], ['500', MONO], ['400', PEN], ['700', SANS], ['400', PEN]];
/* In the order of `Inks` in map/src/board.rs. */
const INKS = ['--bg', '--ink', '--soft', '--line', '--blue', '--green', '--red', '--orange'];

/* A piece of a line with round ends, or a filled box. One pixel at the edge is half see-through, so it's smooth. */
const LINES = [`#version 300 es
layout(location=0) in vec4 ends; layout(location=1) in float thick; layout(location=2) in vec4 color;
uniform vec2 screen; uniform vec3 place;
out vec2 at; flat out vec3 size; flat out vec4 ink;
void main(){
 vec2 a=ends.xy*place.x+place.yz, b=ends.zw*place.x+place.yz, corner=vec2(gl_VertexID&1,gl_VertexID>>1&1)*2.-1.;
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
/* A picture that's already there, put down again somewhere else. */
const COPY = [`#version 300 es
uniform vec2 screen; uniform vec4 spot; out vec2 at;
void main(){ at=vec2(gl_VertexID&1,gl_VertexID>>1); gl_Position=vec4((spot.xy+at*spot.zw)/screen*vec2(2,-2)+vec2(-1,1),0,1); at.y=1.-at.y; }`, `#version 300 es
precision mediump float;
uniform sampler2D letters; in vec2 at; out vec4 color;
void main(){ color=texture(letters,at); }`];
/* The sheet says how far each of its pixels is from a letter's edge, up to 8 pixels of the sheet, and 4 of those are one unit on the board. */
const LETTERS = [`#version 300 es
layout(location=0) in vec2 spot; layout(location=1) in vec2 size; layout(location=2) in vec2 from; layout(location=3) in vec4 color;
uniform vec2 screen; uniform vec3 place; uniform vec2 sheet; uniform float still;
out vec2 at; flat out vec4 ink;
void main(){
 vec2 corner=vec2(gl_VertexID&1,gl_VertexID>>1&1), wide=size*65535.;
 at=(from*65535.+corner*wide)/sheet; ink=vec4(color.rgb,1);
 float line=spot.y*place.x+place.z;
 vec2 p=vec2(spot.x*place.x+place.y,mix(line,floor(line+.5),still))+(corner*wide-vec2(0,floor(color.a*255.+.5)))*place.x/4.;
 gl_Position=vec4(p/screen*vec2(2,-2)+vec2(-1,1),0,1);
}`, `#version 300 es
precision highp float;
uniform sampler2D letters; uniform float sharp; in vec2 at; flat in vec4 ink; out vec4 color;
void main(){ color=ink*clamp((texture(letters,at,-1.5).r-.5)*sharp+.5,0.,1.); }`];

const WIDTH = 2048;
/** Everything that draws: it keeps lists on the graphics chip, and `draw` puts one picture on the canvas. */
function painter(canvas) {
  const gl = canvas.getContext('webgl2', { antialias: false, alpha: true, powerPreference: 'high-performance' });
  if (!gl) throw new Error('This browser has no WebGL 2.');
  const program = sources => {
    const p = gl.createProgram();
    sources.forEach((s, i) => {
      const x = gl.createShader(i ? gl.FRAGMENT_SHADER : gl.VERTEX_SHADER);
      gl.shaderSource(x, s); gl.compileShader(x); gl.attachShader(p, x);
      if (!gl.getShaderParameter(x, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(x));
    });
    gl.linkProgram(p);
    return { p, screen: gl.getUniformLocation(p, 'screen'), place: gl.getUniformLocation(p, 'place'), sheet: gl.getUniformLocation(p, 'sheet'), still: gl.getUniformLocation(p, 'still'), sharp: gl.getUniformLocation(p, 'sharp'), spot: gl.getUniformLocation(p, 'spot'), ink: gl.getUniformLocation(p, 'ink') };
  };
  /* What's in a list: how many bytes one entry has, and for each part of it how many numbers, their type, and where they start. A faint link is two entries in one: its two ends. The others come four times, once for each corner.
     All of these are types that graphics chips read as they are. For others, some browsers go through the whole list first. */
  const F = gl.FLOAT, B = gl.UNSIGNED_BYTE, S = gl.UNSIGNED_SHORT, KINDS = { faint: [16, [2, F, 0]], lines: [24, [4, F, 0], [1, F, 16], [4, B, 20]], letters: [20, [2, F, 0], [2, S, 8], [2, S, 12], [4, B, 16]] };
  let faint, lines, letters, copy, lists, texture, high, crowd, corners, most;
  const setup = () => {
    faint = program(FAINT); lines = program(LINES); letters = program(LETTERS); copy = program(COPY);
    lists = []; corners = gl.createBuffer(); most = 0; texture = gl.createTexture(); high = 0; crowd = null;
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  };
  const list = kind => {
    const all = gl.createVertexArray(), buffer = gl.createBuffer(), [bytes, ...parts] = KINDS[kind];
    gl.bindVertexArray(all); gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    parts.forEach(([n, type, at], i) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, type, type != F, kind == 'faint' ? 8 : bytes, at); });
    if (kind != 'faint') gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, corners);
    return { all, buffer, n: 0 };
  };
  /* Each line and each letter is two triangles, and all of them take their corners in the same order. */
  const enough = n => {
    if (n <= most) return;
    most = Math.max(n, most * 2, 8192);
    const order = new Uint32Array(6 * most);
    for (let i = 0, k = 0; k < 4 * most; k += 4) for (const c of [0, 1, 2, 2, 1, 3]) order[i++] = k + c;
    gl.bindVertexArray(null); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, corners); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, order, gl.STATIC_DRAW);
  };
  /* All of a list, or some parts of it: where each one starts, and how many things it has. */
  const one = (l, parts = [[0, l?.n]]) => { if (!l?.n) return; gl.bindVertexArray(l.all); for (const [from, n] of parts) { gl.drawElements(gl.TRIANGLES, 6 * n, gl.UNSIGNED_INT, 24 * from); paint.things += n; } };
  const thin = (w, h, scale, x, y, ink) => { gl.useProgram(faint.p); gl.uniform2f(faint.screen, w, h); gl.uniform3f(faint.place, scale, x, y); gl.uniform4f(faint.ink, ...ink); gl.bindVertexArray(lists[0].all); gl.drawArrays(gl.LINES, 0, lists[0].n * 2); paint.things += lists[0].n; };
  /* Tens of thousands of faint links are a lot of work, even for a graphics chip. So they get drawn once, with a quarter of a screen more on each side, and that picture moves along with the board.
     While the zoom changes, it gets stretched, and drawn anew once that would show. */
  const crowded = (w, h, scale, still, x, y, ink) => {
    const W = Math.ceil(w * 1.5), H = Math.ceil(h * 1.5), look = ink.join(), fits = () => {
      if (!crowd || crowd.old || crowd.W != W || crowd.H != H) return null;
      const by = scale / crowd.scale, left = x - crowd.x * by, up = y - crowd.y * by;
      return (still ? by == 1 && crowd.look == look && Math.abs(left - Math.round(left)) + Math.abs(up - Math.round(up)) < .01 : by > .6 && by < 1.7) && left <= 0 && up <= 0 && left + W * by >= w && up + H * by >= h ? [left, up, W * by, H * by] : null;
    };
    let spot = fits();
    if (!spot) {
      if (crowd?.W != W || crowd.H != H) {
        if (crowd) { gl.deleteTexture(crowd.to); gl.deleteFramebuffer(crowd.frame); }
        crowd = { W, H, to: gl.createTexture(), frame: gl.createFramebuffer() };
        gl.bindTexture(gl.TEXTURE_2D, crowd.to); gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA8, W, H);
        for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
        gl.bindFramebuffer(gl.FRAMEBUFFER, crowd.frame); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, crowd.to, 0);
      }
      const left = Math.round((W - w) / 2), up = Math.round((H - h) / 2);
      Object.assign(crowd, { old: false, scale, look, x: x + left, y: y + up });
      gl.bindFramebuffer(gl.FRAMEBUFFER, crowd.frame); gl.viewport(0, 0, W, H); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
      thin(W, H, scale, crowd.x, crowd.y, ink);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, w, h);
      spot = [-left, -up, W, H];
    }
    gl.useProgram(copy.p); gl.uniform2f(copy.screen, w, h); gl.uniform4f(copy.spot, ...spot);
    gl.bindTexture(gl.TEXTURE_2D, crowd.to); gl.bindVertexArray(null); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  };
  setup();
  const paint = {
    gl, setup, things: 0,
    /* New rows of the sheet with the letters. */
    letters(memory, at, rows, first, end) {
      gl.bindTexture(gl.TEXTURE_2D, texture);
      gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
      if (rows != high) {
        high = rows; [first, end] = [0, rows];
        gl.texImage2D(gl.TEXTURE_2D, 0, gl.R8, WIDTH, rows, 0, gl.RED, B, null);
        for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR], [gl.TEXTURE_MAG_FILTER, gl.LINEAR], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
      }
      gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, first, WIDTH, end - first, gl.RED, B, new Uint8Array(memory, at + first * WIDTH, (end - first) * WIDTH));
      gl.generateMipmap(gl.TEXTURE_2D);
    },
    /* A new list. The numbers are the ones that `Picture` in map/src/app.rs has. */
    keep(i, memory, at, n) {
      const kind = i ? i > 1 && (i - 2) % 3 == 2 ? 'letters' : 'lines' : 'faint', l = lists[i] ||= list(kind);
      if (!i && crowd) crowd.old = true;
      if (l.n = n) { if (i) enough(n); gl.bindBuffer(gl.ARRAY_BUFFER, l.buffer); gl.bufferData(gl.ARRAY_BUFFER, new Uint8Array(memory, at, n * KINDS[kind][0] * (i ? 4 : 1)), gl.STATIC_DRAW); }
    },
    draw(scale, still, ink, marks, tiles, [shore, across]) {
      const { width: w, height: h } = canvas, use = p => { gl.useProgram(p.p); gl.uniform2f(p.screen, w, h); return p.place; };
      paint.things = 0;
      gl.viewport(0, 0, w, h); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT);
      // Behind the border, the board has another color.
      const from = Math.max(0, Math.round(shore)), rest = (across ? h : w) - from;
      if (paint.sand && rest > 0) { gl.enable(gl.SCISSOR_TEST); across ? gl.scissor(0, 0, w, rest) : gl.scissor(from, 0, rest, h); gl.clearColor(...paint.sand, 1); gl.clear(gl.COLOR_BUFFER_BIT); gl.disable(gl.SCISSOR_TEST); }
      if (lists[0]?.n > 4000) crowded(w, h, scale, still, ...marks, ink); else if (lists[0]?.n) thin(w, h, scale, ...marks, ink);
      const place = use(lines);
      for (const [i, x, y] of tiles) { gl.uniform3f(place, scale, x, y); one(lists[2 + 3 * i]); }
      gl.uniform3f(place, scale, ...marks); one(lists[1]);
      for (const [i, x, y, boxes] of tiles) { gl.uniform3f(place, scale, x, y); one(lists[3 + 3 * i], boxes); }
      if (!high) return;
      gl.bindTexture(gl.TEXTURE_2D, texture);
      const spot = use(letters); gl.uniform2f(letters.sheet, WIDTH, high); gl.uniform1f(letters.still, still); gl.uniform1f(letters.sharp, 16 * scale / 4);
      for (const [i, x, y, , words] of tiles) { gl.uniform3f(spot, scale, x, y); one(lists[4 + 3 * i], words); }
    },
  };
  return paint;
}

/** How long pictures take, for whoever wants to know: the key T shows and hides it. */
function clock(canvas, paint) {
  const { gl } = paint;
  const box = document.createElement('pre'), chip = gl.getExtension('EXT_disjoint_timer_query_webgl2'), info = gl.getExtension('WEBGL_debug_renderer_info');
  box.style.cssText = 'position:absolute;z-index:9;left:12px;top:76px;margin:0;padding:10px 12px;font:13px/1.5 ui-monospace,Consolas,monospace;background:#111d;color:#fff;border-radius:6px;pointer-events:none;white-space:pre';
  canvas.after(box);
  const now = () => performance.now(), kept = { gap: [], hand: [], code: [], chip: [] }, open = [];
  let last = 0, went = false, stopped = false;
  const add = (k, v) => { kept[k].push(v); if (kept[k].length > 240) kept[k].shift(); };
  const line = (name, l) => { const s = [...l].sort((a, b) => a - b), at = p => (s[Math.min(s.length - 1, s.length * p | 0)] ?? 0).toFixed(1).padStart(6); return name + (s.length ? `${at(.5)} usual ${at(.95)} slow ${at(1)} worst` : '  not known'); };
  const write = () => { if (stopped) return; box.textContent = [`${canvas.width} × ${canvas.height} pixels, ${paint.boxes?.join(' boxes in the window of ')} unfolded, ${paint.things} lines and letters`, info ? gl.getParameter(info.UNMASKED_RENDERER_WEBGL).slice(0, 70) : '', line('between pictures', kept.gap), line('behind your hand', kept.hand), line('our code        ', kept.code), line('graphics chip   ', kept.chip), 'in milliseconds, over the last 240 pictures'].filter(Boolean).join('\n'); setTimeout(write, 400); };
  write();
  return {
    /* Draw, and have the graphics chip say how long it took. The answer comes a few pictures later. */
    draw(show) {
      while (open.length && gl.getQueryParameter(open[0], gl.QUERY_RESULT_AVAILABLE)) { const q = open.shift(); if (!gl.getParameter(chip.GPU_DISJOINT_EXT)) add('chip', gl.getQueryParameter(q, gl.QUERY_RESULT) / 1e6); gl.deleteQuery(q); }
      const q = chip && open.length < 9 && gl.createQuery();
      if (q) gl.beginQuery(chip.TIME_ELAPSED_EXT, q);
      show();
      if (q) { gl.endQuery(chip.TIME_ELAPSED_EXT); open.push(q); }
    },
    /* Gaps only count while something moves. `fed` is when the mouse was where this picture has it. The way to the screen comes on top, and no page can see that. */
    done(took, more, fed) { const t = now(); add('code', took); if (fed) add('hand', t - fed); if (went && t - last < 100) add('gap', t - last); last = t; went = more; },
    stop() { stopped = true; box.remove(); return null; },
  };
}

/** The graph as bytes, the way `read` in map/src/lib.rs takes it. */
function pack({ start, note, nodes, links }) {
  const parts = [], words = new TextEncoder(), number = n => parts.push(new Uint8Array(new Uint32Array([n]).buffer)), text = s => { const b = words.encode(s); number(b.length); parts.push(b); };
  number(start.length); start.forEach(number);
  number(note.length); note.forEach(text);
  number(nodes.length); for (const n of nodes) { number(n.look | n.idea << 8 | n.part << 9 | n.trusted << 10); number(n.needs); text(n.name); text(n.small); }
  number(links.length); parts.push(new Uint8Array(new Uint32Array(links.flat()).buffer));
  const all = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0; for (const p of parts) { all.set(p, at); at += p.length; }
  return all;
}

/**
 * Open the map on a canvas. `graph` is { start, note, nodes: [{ name, small, look, idea, part, trusted, needs }], links: [[from, to, by hand or not]] }. `needs` has one bit for each trusted idea that something rests on.
 * `free` says which part of the canvas nothing covers, as [x, y, width, height]. `on` hears about it when something gets opened, folded or pointed at, and in each picture where the border is.
 */
export async function open(canvas, graph, free, on) {
  const file = fetch(new URL('map.wasm', import.meta.url), { cache: 'no-cache' }).then(r => { if (!r.ok) throw new Error('map.wasm: ' + r.status); return r.arrayBuffer(); });
  let paint = painter(canvas), times = null, ready = () => {}, stopped = false, asked = 0, fed = 0;

  /* The letters: the browser draws each one once, white on black, and map/src/text.rs works out the rest. */
  const pen = document.createElement('canvas').getContext('2d', { alpha: false, willReadFrequently: true });
  let font = '';
  const use = (i, pixels) => { const f = `${FONTS[i][0]} ${pixels}px ${FONTS[i][1]}`; if (f != font) pen.font = font = f; };
  const char = String.fromCodePoint;
  const imports = { map: {
    clock: () => performance.now(),
    measure(i, a, b) { use(i, 100); return pen.measureText(b ? char(a, b) : char(a)).width; },
    letter(i, a, pixels, x, y, w, h, to) {
      if (pen.canvas.width < w || pen.canvas.height < h) { pen.canvas.width = Math.max(w, 160); pen.canvas.height = Math.max(h, 160); font = ''; }
      use(i, pixels); pen.fillStyle = '#000'; pen.fillRect(0, 0, w, h); pen.fillStyle = '#fff'; pen.fillText(char(a), x, y);
      const from = new Uint32Array(pen.getImageData(0, 0, w, h).data.buffer), white = new Uint8Array(raw.memory.buffer, to, w * h);
      for (let i = 0; i < white.length; i++) white[i] = from[i];
    },
  } };
  const { instance } = await WebAssembly.instantiate(await file, imports);
  const raw = instance.exports;

  /* If anything in it ever breaks, the page shows its list instead. */
  const call = new Proxy({}, { get: (_, name) => (...a) => { if (stopped) return 0; try { return raw[name](...a); } catch (e) { stopped = true; console.error(e); on.broken(); return 0; } } });
  const send = bytes => { const at = call.room(bytes.length); if (!stopped) new Uint8Array(raw.memory.buffer).set(bytes, at); };
  const NEWS = [, 'board', 'open', 'move', 'over', 'nothing', 'fold'];
  const hear = () => { for (let n; (n = call.news());) on[NEWS[n & 15]](n >>> 8, n >> 4 & 15); };
  const wake = () => { if (!asked && !stopped) asked = requestAnimationFrame(draw); };
  /* The browser says when each picture is due. Going by that, and not by when this runs, keeps the steps even. */
  function draw(due = performance.now()) {
    asked = 0;
    if (!canvas.width || !canvas.clientWidth || paint.gl.isContextLost()) return;
    const from = performance.now(), at = call.picture(due);
    if (stopped) return;
    const { buffer } = raw.memory, bits = new Uint32Array(buffer, at), place = new Float32Array(buffer, at), [todo, lists, tiles, sheet, rows, first, end] = bits;
    if (end) paint.letters(buffer, sheet, rows, first, end);
    let i = 19;
    for (; i < 19 + 3 * lists; i += 3) paint.keep(bits[i], buffer, bits[i + 1], bits[i + 2]);
    if (todo & 1) {
      const parts = n => Array.from({ length: n }, () => [bits[i++], bits[i++]]);
      const where = Array.from({ length: tiles }, () => { const [t, , , boxes, words] = bits.subarray(i, i += 5); return [t, place[i - 4], place[i - 3], parts(boxes), parts(words)]; });
      const show = () => paint.draw(place[7], place[8], place.subarray(9, 13), place.subarray(13, 15), where, place.subarray(17, 19));
      paint.boxes = [bits[15], bits[16]];
      times ? times.draw(show) : show();
      on.shore(place[17] * canvas.clientWidth / canvas.width, place[18]);
    }
    times?.done(performance.now() - from, todo & 2 || canvas.classList.contains('drag'), fed);
    fed = 0;
    if (todo & 2) wake();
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
    const color = name => { probe.style.color = `var(${name})`; return getComputedStyle(probe).color.match(/[\d.]+/g).slice(0, 3).map(Number); };
    const bytes = INKS.flatMap(name => [...color(name), 255]);
    paint.sand = color('--sand').map(v => v / 255);
    send(new Uint8Array(bytes)); act('look')(); ready();
  };
  canvas.addEventListener('webglcontextlost', e => e.preventDefault());
  canvas.addEventListener('webglcontextrestored', () => { paint.setup(); look(); });

  // ---- fingers, mouse and wheel
  const spot = e => { const b = canvas.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top]; }, now = () => performance.now();
  canvas.addEventListener('pointerdown', e => { if (e.button) return; canvas.setPointerCapture(e.pointerId); act('press')(e.pointerId, ...spot(e), now()); });
  canvas.addEventListener('pointermove', e => {
    if (e.pointerType != 'mouse' && !canvas.hasPointerCapture(e.pointerId)) return;
    if (call.moved(e.pointerId, ...spot(e), now())) { fed = e.timeStamp; hear(); wake(); }
    canvas.classList.toggle('drag', e.buttons == 1);
  });
  canvas.addEventListener('pointerup', e => { canvas.classList.remove('drag'); act('release')(e.pointerId, now(), 0); });
  canvas.addEventListener('pointercancel', e => { canvas.classList.remove('drag'); act('release')(e.pointerId, now(), 1); });
  canvas.addEventListener('pointerleave', () => act('leave')());
  // A mouse wheel zooms. Two fingers on a trackpad move the board, and pinching there comes as a wheel with Ctrl. How a scroll starts tells which one it is.
  let mouse = false, turned = 0;
  canvas.addEventListener('wheel', e => {
    e.preventDefault(); fed = e.timeStamp;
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
    else if (k == 't' || k == 'T') { times = times ? times.stop() : clock(canvas, paint); wake(); }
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
  // While nothing else happens, get the letters ready that unfolding will need.
  const soon = window.requestIdleCallback || (f => setTimeout(f, 40)), prepare = () => { if (call.prepare()) soon(prepare); };
  soon(prepare); ready = () => soon(prepare);
  if (stopped) throw new Error('The map stopped.');
  return { resize, about: (dir, k) => call.about(dir, k), mask: () => call.mask(), ...Object.fromEntries(['go', 'show', 'fit', 'everything', 'start_over', 'filter', 'side', 'zoom_step'].map(n => [n, act(n)])) };
}
