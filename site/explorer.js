/* The explorer: a compiled function next to its machine code, and which part of it made which instructions.
 *
 * Nothing here gets compiled. `make.py` writes a file for each function, `code/NAME.json`, from what the build made: scripts/Links.lean says how each instruction got its step, and each step its place in the function.
 * A step without a place has none that Lean could tell for sure, and then this says so.
 *
 * A `piece` is a place in the Lean function that at least one step belongs to. It has the same color everywhere. */
const CHIPS = { x86: { name: 'x86-64', args: ['rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9'], gives: ['rax', 'rdx'] }, arm: { name: 'Arm', args: ['x0', 'x1', 'x2', 'x3', 'x4', 'x5', 'x6', 'x7'], gives: ['x0', 'x1'] } };
const TINTS = 8;
let $, esc, txt, api, D = null, now = '', pinned = null, pane = 'x86', bytes = false, whole = false, ready = false;
const files = new Map(), main = () => $('exmain'), all = () => api.G().functions, one = k => all().find(f => f.key == k), last = n => n.replace(/^(Tests|LeanLean)\./, '').replace(/^(X86|Arm)\./, '');

/** Put `tag(places)` around each stretch of the highlighted code, where `places` are those of `spans` that it's in, the smallest one last. */
function mark(html, spans, tag) {
  const cuts = [...new Set(spans.flat())].sort((a, b) => a - b); let at = 0, out = '';
  for (const m of html.matchAll(/(<[^>]*>)|((?:&#\d+;|[^<&])+)/g)) {
    if (m[1]) { out += m[1]; continue }
    const letters = m[2].match(/&#\d+;|[^]/gu);
    for (let i = 0; i < letters.length;) {
      const next = cuts.find(c => c > at) ?? Infinity, n = Math.min(letters.length - i, next - at), text = letters.slice(i, i + n).join('');
      const inside = spans.map((s, k) => [s, k]).filter(([s]) => s[0] <= at && at < s[1]).sort(([a], [b]) => b[1] - b[0] - (a[1] - a[0])).map(x => x[1]);
      out += inside.length ? `<i class="pc t${inside.at(-1) % TINTS}" data-in="${inside.join(' ')}">${text}</i>` : text;
      at += n; i += n;
    }
  }
  return out;
}

/* the list of all functions, by the note on the map that they belong to */
function groups(q) {
  const l = new Map(), names = new Map(api.G().ideas.map(x => [x.id, x.name]));
  for (const f of all()) { if (q && !f.name.toLowerCase().includes(q)) continue; const k = f.ideas[0] || ''; if (!l.has(k)) l.set(k, []); l.get(k).push(f) }
  return [...[...names.keys()].filter(k => l.has(k)), ...(l.has('') ? [''] : [])].map(k => [names.get(k) || 'The rest', l.get(k)]);
}
function list() {
  const q = $('exq').value.trim().toLowerCase(), here = one(now), g = groups(q);
  $('exl').innerHTML = g.map(([name, l]) => `<details${q ? ' open' : ` name="group"${l.includes(here) ? ' open' : ''}`}><summary>${esc(name)}&nbsp;<small>${l.length}</small></summary><ul>${l.map(f => `<li><a href="#code-${f.key}"${f == here ? ' aria-current="true"' : ''}>${esc(f.name).replace(/([._])/g, '$1<wbr>')}</a></li>`).join('')}</ul></details>`).join('') || '<p class="note">No function has that in its name.</p>';
}

/* one function */
function listing(chip, parts, colors) {
  const c = D.chips[chip];
  return c.parts.map((p, k) => {
    const steps = parts[k].steps, to = [...new Set(p.lines.map(l => l[4]).filter(a => a > 0))].sort((a, b) => a - b), names = new Map(to.map((a, i) => [a, `L${i + 1}`]));
    const rows = p.lines.map(([s, at, hex, words, goes]) => {
      let h = esc(words).replace(/^(\S+)/, '<b>$1</b>');
      if (goes != null) {
        const f = goes === 0 ? p.name : typeof goes == 'string' && goes, key = f && f != c.parts[0].name && all().find(x => x.full == f)?.key;
        h = `<b>${esc(words.split(' ')[0])}</b> ` + (key ? `<a href="#code-${key}">${esc(last(f))}</a>` : f ? esc(last(f)) : names.get(goes));
      }
      const st = steps[s], piece = st?.[3].length ? D.pieceOf(st[3].at(-1)) : -1;
      return (names.has(at) ? `<div class="lb">${names.get(at)}:</div>` : '') + `<div class="ln${piece < 0 ? '' : ' t' + piece % TINTS}" data-step="${k}:${s}" data-of="${chip}"><span class="at">${at}</span><span class="hex">${hex.replace(/(..)(?=.)/g, '$1 ')}</span><span class="as">${h}</span></div>`;
    }).join('');
    return `<div class="fn">${esc(last(p.name))}:</div>${rows}`;
  }).join('');
}
const brief = text => text.replace(/\bcall (?:Tests|LeanLean)\.(?:X86\.|Arm\.)?/, 'call ');
function stepList(chip, colors) {
  const c = D.chips[chip], own = c.parts.some(p => p.steps) ? c : D.chips.x86;
  return own.parts.map((p, k) => `<div class="fn">${esc(last(p.name))}</div>` + p.steps.map(([d, text, , spans], s) => {
    const piece = spans.length ? D.pieceOf(spans.at(-1)) : -1;
    return `<button type="button" class="ln${piece < 0 ? '' : ' t' + piece % TINTS}" data-step="${k}:${s}" data-of="${D.same ? 'x86 arm' : chip}" style="padding-left:${10 + d * 18}px"><span class="as">${colors.lean(brief(text))}</span></button>`;
  }).join('')).join('');
}
const stack = s => !s || s == '?' ? '' : s == '0' ? ', no stack' : /^\d+$/.test(s) ? `, and ${s} of stack` : ', and stack that depends on the input';
const stepsOf = chip => (D.chips[chip].parts.some(p => p.steps) ? D.chips[chip] : D.chips.x86).parts;

function show(k, d) {
  if (k != now) whole = false;
  D = d; now = k; pinned = null;
  const chips = Object.keys(d.chips), spans = new Map(); if (!d.chips[pane]) pane = chips[0];
  d.same = chips.length < 2 || !d.chips.arm.parts.some(p => p.steps);
  for (const c of chips) for (const p of d.chips[c].parts) for (const s of p.steps || []) for (const x of s[3]) if (!spans.has(x.join())) spans.set(x.join(), x);
  d.pieces = [...spans.values()].sort((a, b) => a[0] - b[0] || b[1] - a[1]); const at = new Map(d.pieces.map((x, i) => [x.join(), i])); d.pieceOf = x => at.get(x.join());
  const colors = d.pens = api.colors(d.code, d.math || d.chips[pane].math), notes = d.ideas.filter(i => api.has(i)), steps = chips.flatMap(c => stepsOf(c).flatMap(p => p.steps)), linked = steps.filter(s => s[3].length).length;
  const second = d.chips[chips[0]].parts.some(p => /\.making/.test(p.name)), claim = d.chips[pane], both = chips.length == 2;
  const own = api.lean(d.full), lean = mark(colors.lean(d.code), d.pieces, null);
  const regs = c => { const a = d.chips[c].parts[0].args || [], r = CHIPS[c]; return a.length ? `<p class="regs">${a.map((n, i) => `<span>${txt('`' + n + '`', colors)} in <code>${r.args[i]}</code></span>`).join(' ')}<span>the answer in <code>${r.gives[0]}</code></span></p>` : '' };
  const says = c => `<div class="two" data-sk="proved"><div><h4>In Lean</h4><pre tabindex="0">${api.colors(c.claim, c.math).lean(c.claim)}</pre></div><div><h4>In math</h4>${c.math ? `<p class="m">${api.colors(c.claim, c.math).math(c.math)}</p>` : '<p class="note">This one has no short form in math yet. The Lean says it exactly.</p>'}</div></div>`;
  main().innerHTML = `<header><h2 tabindex="-1" id="exname">${esc(d.name)}</h2>
<p class="facts2">${chips.map(c => `<span><b>${CHIPS[c].name}</b> ${d.chips[c].bytes.toLocaleString('en-US')} bytes${stack(d.chips[c].stack)}</span>`).join('')}</p>
<div class="chips">${notes.map(i => `<button type="button" class="onmap" data-about="${i}">About: ${esc(api.name(i))} ↓</button>`).join('')}<a class="onmap" href="${esc(api.link(d))}">${esc(d.file)}, line ${d.line}</a></div></header>
<div class="exwork"><div class="exsrc${d.math ? '' : ' one'}" data-sk="btn"><div><h3>In Lean</h3><pre tabindex="0" id="exlean">${lean}</pre></div><div>${d.math ? `<h3>In math</h3><p class="m">${api.low(colors.math(d.math))}</p>` : ''}${d.english ? `<p class="en">${txt(d.english[0].toUpperCase() + d.english.slice(1))}</p>` : ''}</div></div>
<div class="extell"><div class="exsay" id="extell" aria-live="polite"></div></div>
<div class="extabs" role="group" aria-label="What to show">${chips.map(c => `<button type="button" data-pane="${c}">${CHIPS[c].name}</button>`).join('')}<button type="button" data-pane="steps">Steps</button><label><input type="checkbox" id="exb"${bytes ? ' checked' : ''}> Show the bytes</label></div>
<div class="panes${both ? '' : ' few'}${bytes ? ' hexed' : ''}" id="panes"><section data-is="steps"><h3>The steps in between</h3><p class="regs">What the compiler makes of it before it picks instructions.${d.same || !both ? '' : ' These are the ones for x86-64. On Arm they differ a little.'}</p><div class="code">${stepList(chips[0], colors)}</div><button type="button" class="more"></button></section>${chips.map(c => `<section data-is="${c}"><h3>${CHIPS[c].name}</h3>${regs(c)}<div class="code">${listing(c, stepsOf(c), colors)}</div><button type="button" class="more"></button></section>`).join('')}</div>
<p class="note exhow">${second ? 'This function makes new values. For that, the compiler writes a second function that also takes care of the memory, and the steps come from that one. So the colors stop at the steps.' : linked == steps.length ? 'What has the same color belongs together. Lean says so: for each step, the proof has the part of the function that it stands for.' : linked ? 'What has the same color belongs together. Lean says so: for each step, the proof has the part of the function that it stands for. A step without a color does something that your function doesn\'t say in one place, like finding out where a value is.' : 'Here Lean can\'t tie a step to one place in the function, so there are no colors.'} Which instructions belong to a step is always exact: put together, they are the proved bytes.</p></div>
<h3 class="exh">What's proved about these bytes</h3>${says(claim)}<p>${/: Returns /.test(claim.claim.replace(/\s+/g, ' ')) ? 'Calling the code always comes back with what the function answers. It changes no memory but what came with the argument and its own part of the stack.' : 'Calling the code always comes back with what the function answers, or it says that there wasn\'t enough memory.'} <a href="#returns">What every claim promises</a> is on the map.</p>
${d.hand.map(h => `<h3 class="exh">${esc(h.name)}${h.chip && both ? `, for ${CHIPS[h.chip].name}` : ''}</h3>${says({ claim: h.code, math: h.math })}<p>${txt(h.english[0].toUpperCase() + h.english.slice(1))}</p><p class="src"><a href="${esc(api.link(h))}">${esc(h.file)}, line ${h.line}</a></p>`).join('')}
<h3 class="exh">What that depends on, without a proof</h3><ul class="trusts">${api.trusts(chips.reduce((m, c) => m | d.chips[c].needs, 0)).map(x => `<li><a href="#${x.id}">${esc(x.name)}</a>${txt(x.does)}</li>`).join('')}</ul>
<p>At the very bottom, the proof rests on ${(l => l.length ? l.map((a, i) => (i ? i == l.length - 1 ? ' and ' : ', ' : '') + `<a href="#axiom-${a[0]}"><code>${a[1]}</code></a>`).join('') + (l.length == 1 ? ', one of Lean\'s three axioms.' : l.length == 3 ? ', Lean\'s three axioms.' : ', two of Lean\'s three axioms.') : 'no axiom at all.')(api.axioms(chips.reduce((m, c) => m | d.chips[c].axioms, 0)))}</p>
${[own, ...notes].filter(Boolean).map(i => `<section class="d about" data-for="${i}"><a class="onmap" href="#${i}">Show it on the map</a>${api.details(i, k)}</section>`).join('')}`;
  for (const m of main().querySelectorAll('.two .m')) m.innerHTML = api.low(m.innerHTML);
  api.ink(main()); tabs(); cut(); tell(null); list();
}
const tabs = () => { $('panes').dataset.now = pane; for (const b of main().querySelectorAll('[data-pane]')) b.setAttribute('aria-pressed', b.dataset.pane == pane) };

/* What's picked is a piece of the function, or one step. Everything that belongs to it lights up. */
function light(x) {
  const on = new Set(), pieces = new Set(), chips = Object.keys(D.chips);
  if (x?.piece != null) { pieces.add(x.piece); for (const c of chips) stepsOf(c).forEach((p, k) => p.steps.forEach((s, i) => { if (s[3].some(z => D.pieceOf(z) == x.piece)) on.add(c + k + ':' + i) })) }
  else if (x) {
    const [k, i] = x.step.split(':'), s = stepsOf(x.of)[k].steps[i]; s[3].forEach(z => pieces.add(D.pieceOf(z)));
    for (const c of chips) if (D.same || c == x.of) on.add(c + x.step); else stepsOf(c).forEach((p, k) => p.steps.forEach((t, i) => { if (t[3].length && s[3].length && t[3].at(-1).join() == s[3].at(-1).join()) on.add(c + k + ':' + i) }));
  }
  for (const e of main().querySelectorAll('[data-step]')) e.classList.toggle('lt', e.dataset.of.split(' ').some(c => on.has(c + e.dataset.step)));
  for (const e of $('exlean').querySelectorAll('.pc')) e.classList.toggle('lt', e.dataset.in.split(' ').some(p => pieces.has(+p)));
  main().classList.toggle('lit', !!x); return on;
}
const short = s => s.length > 90 ? s.slice(0, 90) + '…' : s;
function tell(x) {
  const e = $('extell'); e.classList.toggle('all', !!x && x == pinned); main().classList.toggle('pinned', !!pinned); low(); if (!x) { e.innerHTML = `<p class="note">${matchMedia('(hover:hover)').matches ? 'Point at' : 'Tap'} ${D.pieces.length ? 'any part of the Lean, a step or an instruction' : 'a step or an instruction'}, to see what belongs to it.</p>`; return }
  const chips = Object.keys(D.chips), steps = [...light(x)], count = c => new Set(steps.filter(s => s.startsWith(c)).map(s => s.slice(c.length))), n = c => { const l = count(c); return D.chips[c].parts.reduce((a, p, k) => a + p.lines.filter(z => l.has(k + ':' + z[0])).length, 0) };
  const many = chips.map(c => `${n(c)} on ${CHIPS[c].name}`).join(', '), c = D.pens;
  if (x.piece != null) { const [a, b] = D.pieces[x.piece], s = [...D.code].slice(a, b).join(''); e.innerHTML = `<p><code>${c.lean(short(s))}</code> became these instructions: ${many}.${x == pinned ? ways() : ''}</p>`; return }
  const [k, i] = x.step.split(':'), s = stepsOf(x.of)[k].steps[i], src = s[3].length && [...D.code].slice(...s[3].at(-1)).join('');
  e.innerHTML = `<p>The step <code>${c.lean(brief(s[1]))}</code> has these instructions: ${many}.${s[2] ? ` The proof says what it is in Lean: <code>${c.lean(short(s[2]))}</code>.` : ''}${src ? '' : ' No single place in the function says this.'}${x == pinned ? ways() : ''}</p>`;
}
/* While the bar waits at the bottom of the window, it grows upwards. */
const low = () => { const e = main().querySelector('.extell'); if (e && pinned) e.classList.toggle('low', e.getBoundingClientRect().top > innerHeight / 2) };
const pick = e => { const p = e.target.closest('.pc'), s = e.target.closest('[data-step]'); return p && $('exlean').contains(p) ? { piece: +p.dataset.in.split(' ').at(-1) } : s ? { step: s.dataset.step, of: s.dataset.of.split(' ')[0] } : null };
const same = (a, b) => a && b && a.piece == b.piece && a.step == b.step && a.of == b.of;
/* No box scrolls up and down by itself. So a long one shows only its first part until somebody asks for the rest, and what lit up somewhere else on the page gets a button that goes there. */
const LONG = 80;
function cut() {
  $('panes').classList.toggle('brief', !whole);
  for (const b of main().querySelectorAll('.more')) { const n = b.previousElementSibling.childElementCount; b.parentElement.classList.toggle('long', n > LONG); b.textContent = whole ? 'Show less' : `Show all ${n.toLocaleString('en-US')} lines`; b.setAttribute('aria-expanded', whole) }
}
const lit = is => is == 'lean' ? $('exlean').querySelector('.lt') : $('panes').querySelector(`[data-is=${is}] .lt`);
const seen = e => { const a = e.getBoundingClientRect(), t = $('extell').getBoundingClientRect(), low = t.top > innerHeight / 2; return a.height && a.top >= (low ? 0 : t.top < 1 ? t.bottom : 0) && a.bottom <= (low ? Math.min(t.top, innerHeight) : innerHeight) };
const ways = () => [['lean', 'in the Lean'], ['steps', 'in the steps'], ...Object.keys(D.chips).map(c => [c, `on ${CHIPS[c].name}`])].filter(([is]) => { const e = lit(is); return e && (is == 'lean' || getComputedStyle(e.closest('section')).display != 'none') && !seen(e) }).map(([is, name]) => `<button type="button" data-reach="${is}">Go to it ${name}</button>`).join('');
function go(is) {
  if (!lit(is).getClientRects().length) { whole = true; cut() }
  addEventListener('scrollend', () => { if (pinned) tell(pinned) }, { once: true });
  const e = lit(is), far = Math.abs(e.getBoundingClientRect().top) > 2 * innerHeight;
  e.scrollIntoView({ block: 'center', behavior: far || matchMedia('(prefers-reduced-motion:reduce)').matches ? 'auto' : 'smooth' });
}

async function file(k) { if (!files.has(k)) files.set(k, fetch(`code/${k}.json`, { cache: 'no-cache' }).then(r => { if (!r.ok) throw r.status; return r.json() }).catch(e => { files.delete(k); throw e })); return files.get(k) }
export async function open(hash, tools) {
  api = tools; $ = api.$; esc = api.esc; txt = (s, c = D?.pens) => api.txt(s, c, D);
  const k = hash.replace(/^code-?/, ''), f = one(k) || one(now) || one('gcd') || all()[0];
  if (location.hash == '#code') history.replaceState(null, '', '#code-' + f.key);      // so that Back finds it again
  if (!ready) {
    ready = true; $('exq').oninput = list;
    $('expick').onclick = () => { const on = $('exlist').classList.toggle('open'); $('expick').setAttribute('aria-expanded', on); if (on) $('exq').focus() };
    main().addEventListener('click', e => {
      const b = e.target.closest('[data-pane]'); if (b) { pane = b.dataset.pane; tabs(); return }
      const to = e.target.closest('[data-reach]'); if (to) { go(to.dataset.reach); return }
      const about = e.target.closest('[data-about]'); if (about) { const s = main().querySelector(`[data-for="${about.dataset.about}"]`); s.scrollIntoView({ behavior: matchMedia('(prefers-reduced-motion:reduce)').matches ? 'auto' : 'smooth' }); s.querySelector('h3').focus({ preventScroll: true }); return }
      const note = e.target.closest('[data-go]'); if (note) { location.hash = '#' + note.dataset.go; return }      // the notes have links to other notes
      if (e.target.closest('.more')) { whole = !whole; cut(); if (!whole) $('panes').scrollIntoView(); return }
      if (e.target.closest('a')) return; const x = pick(e); if (!x) { if (pinned && e.target.closest('.panes,.exsrc')) { pinned = null; light(null); tell(null) } return }
      pinned = same(x, pinned) ? null : x; light(pinned); tell(pinned);
    });
    main().addEventListener('change', e => { if (e.target.id == 'exb') { bytes = e.target.checked; $('panes').classList.toggle('hexed', bytes) } });
    if (matchMedia('(hover:hover)').matches) { let was = null, gap = 0; const off = () => { clearTimeout(gap); gap = 0; if (was) { was = null; light(pinned); tell(pinned) } }; main().addEventListener('pointermove', e => {
      if (e.pointerType == 'touch') return; const x = pick(e);
      // Between two parts, what's lit stays until the mouse is over another one or leaves the box. So nothing flickers on the way.
      if (!x) { if (e.target.closest('.code,#exlean')) { clearTimeout(gap); gap = 0 } else gap ||= was && setTimeout(off, 150); return }
      clearTimeout(gap); gap = 0; if (same(x, was)) return; was = x; light(x); tell(same(x, pinned) ? pinned : x);
    }); main().addEventListener('pointerleave', off); addEventListener('scroll', low, { passive: true }) }
  }
  $('exlist').classList.remove('open'); $('expick').setAttribute('aria-expanded', false);
  if (f.key == now) return; $('expick').firstElementChild.textContent = f.name;
  try { const d = await file(f.key), moved = !!now; show(f.key, d); if (moved) { scrollTo(0, 0); $('exname').focus({ preventScroll: true }) } }
  catch (e) { console.error(e); main().innerHTML = `<p>This function didn't load. <button type="button" class="go2" id="exagain">Try again</button></p>`; $('exagain').onclick = () => open(hash, tools) }
}
/** The pens have come, or the data is new: draw it once more. */
export const again = () => { if (D) show(now, D) };
