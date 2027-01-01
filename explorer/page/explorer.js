/* The proof explorer: one page for each thing that somebody wrote in Lean.
 *
 * `list.js` has the list of everything, and `items/NAME.js` all there is about one thing. The tool in this folder made both out of the finished build. Nothing here works anything out about a proof. It only puts what Lean
 * says next to what somebody wrote about it. What a person wrote is set in handwriting, and all the rest in type. */
const $ = id => document.getElementById(id), H = explorer.head, LIST = explorer.list, at = new Map(LIST.map((x, i) => [x.name, i]));
/** The name in a web address, with only letters, digits and hyphens, because some places drop the rest. */
const key = n => n.replace(/[^A-Za-z0-9]/g, c => c == '.' ? '-' : c == '_' ? '--' : `-u${c.codePointAt(0).toString(16)}-`), names = new Map(LIST.map(x => [key(x.name), x.name]));
const named = h => names.get(h) || decodeURIComponent(h);
const list_ = x => x || [], plural = (n, one, many = one + 's') => `${n.toLocaleString('en-US')} ${n == 1 ? one : many}`;
const last = n => n.split(/[.:]/).pop(), dir = x => x.module.split('.').slice(0, 2).join('.');
const link = (n, text) => at.has(n) ? `<a href="#${key(n)}">${text || esc(n)}</a>` : `<span>${text || esc(n)}</span>`;
const source = (x, words) => { const f = x.module.replaceAll('.', '/') + '.lean'; return H.repo && H.commit ? `<a href="${H.repo}/blob/${H.commit}/${f}#L${x.line}">${f}, line ${x.line}</a>` : `${f}, line ${x.line}` };
const cap = s => s ? s[0].toUpperCase() + s.slice(1) : s;

const loading = new Map();
/** All there is about one item. */
function load(n) {
  if (explorer.items.has(n)) return Promise.resolve(explorer.items.get(n));
  if (!loading.has(n)) loading.set(n, new Promise((yes, no) => {
    explorer.wait.set(n, yes); const s = document.createElement('script'), x = LIST[at.get(n)];
    s.src = `items/${encodeURIComponent(x.key || x.name)}.js`; s.onerror = () => { loading.delete(n); no(Error(`items/${x.key || x.name}.js isn't there`)) }; document.head.append(s);
  }));
  return loading.get(n);
}

/* ---- words */
const part = (d, n) => list_(d.doc.parts).find(p => p.name == n), text = (d, n) => part(d, n)?.text || '', entries = (d, n) => list_(part(d, n)?.entries);
/** What somebody wrote: the names in backticks in the colors that they have in the code. */
const words = (s, pens) => s.split('`').map((x, i) => i % 2 ? `<code${x.length < 22 ? ' class="s"' : ''}>${pens ? pens.lean(x) : esc(x)}</code>` : esc(x).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/\n- /g, '<br>• ')).join('');
/** Every name keeps its color from one end of a page to the other. */
let first = null;
const pensOf = d => colors(d.code || '', text(d, 'Math'), d == first ? undefined : first && colors(first.code || '', text(first, 'Math')).names);
const firstBold = (s, pens) => { const [, a, b] = /^((?:`[^`]*`|[^`])*?[.!?])(?: ([^]*))?$/.exec(s) || [, s]; return `<b>${words(a, pens)}</b>${b ? ' ' + words(b, pens) : ''}` };

/* ---- a row: what Lean has, and what somebody wrote about it */
const uses = s => { const l = list_(s.uses), f = list_(s.found); return l.length || f.length ? `<div class="by">goes by ${l.map(n => link(n, esc(n.replace(/^(LeanLean|Tests)\./, '')))).join(' ')}${f.length ? `${l.length ? ' and ' : ''}Lean's own ${f.map(t => `<span>${esc(t)}</span>`).join(' ')}` : ''}</div>` : '' };
const brings = (s, pens) => { const l = list_(s.brings).filter(([n, t]) => !/^(Nat|Int|Bool|\w*Word|UInt\d+)$/.test(t)); return l.length ? `<div class="brings"><span>with</span>${l.map(([n, t]) => `<div class="lean">${n ? `<b>${esc(n)}</b> : ` : ''}${pens.lean(t)}</div>`).join('')}</div>` : '' };
/** Is this one a helper that only its own file can use? */
let helper = false;
function row(lean, e, problems, pens, { state, with_ } = {}) {
  const wrong = problems.filter(p => p.wrong), missing = problems.filter(p => !p.wrong), s = state || (wrong.length ? 'wrong' : missing.length ? 'missing' : 'ok');
  return `<div class="row"><div>${lean}</div><div class="seam"><i class="${{ ok: '', untold: 'plain' }[s] ?? s}" title="${{ ok: 'Lean has this step, and it has words', missing: 'Words are missing', wrong: "The words don't fit", plain: 'Needs no words', untold: 'Nobody has explained this one yet' }[s]}">${{ ok: '✓', wrong: '✕' }[s] || ''}</i></div><div>
${with_ ? `<p class="note" style="margin-top:4px">Goes with <span class="lab">${esc(with_)}</span>, above.</p>` : ''}${!with_ && e?.says ? `<p class="says hand">${firstBold(cap(e.says), pens)}</p>` : ''}${!with_ && e?.why ? `<p class="why hand">${e.says ? `<b>Why:</b> ${words(e.why, pens)}` : words(cap(e.why), pens)}</p>` : ''}
${with_ ? '' : pair(e, pens)}${problems.map(p => `<p class="gap${p.wrong ? ' wrong' : ''}">${words(p.text)}</p>`).join('')}${s == 'plain' ? `<p class="note" style="margin-top:4px">${helper ? "It's in a helper, so it can do without words." : "It follows from what's there already, so it needs no words."}</p>` : ''}${s == 'untold' ? `<p class="note" style="margin-top:4px">${helper ? "It's in a helper, so it can do without words." : 'Nobody has explained this step yet. Inside of another step, it can do without.'}</p>` : ''}</div></div>`;
}
/** The words for this step, if there are some. One explanation can be about several, and then it stands next to the first. */
const about_ = (l, label) => l.find(e => e.label == label || e.also?.includes(label)), goneOf = (l, there) => l.flatMap(e => [e.label, ...list_(e.also)].filter(x => !there.includes(x)).map(x => x == e.label ? e : { label: x }));
/** What it says in math, next to the same in Lean. */
const pair = (e, pens) => e?.math ? `<div class="pair">${e.code ? `<pre>${pens.lean(e.code)}</pre>` : ''}<p class="math">${pens.math(e.math)}</p></div>` : '';
/** A step that's told by the theorem behind it. */
const goesRow = (d, e, under, pens) => { const l = [e.label, ...list_(e.also)], g = l.map(x => list_(d.goes).find(y => y.label == x)).filter(Boolean);
  return row(g.map(x => `<span class="lab">${link(x.name, esc(x.label))}</span><span>it goes by this</span>${x.says ? `<div class="lean">${pens.lean(x.says.length > 700 ? x.says.slice(0, 700) + ' …' : x.says)}</div>` : ''}`).join(''), e, l.flatMap(x => of(d, 'Proof', under ? `${under} / ${x}` : x)), pens)
    + (list_(e.inner).length ? `<div class="rows sub">${stepRows(d, pens, list_(g[0]?.steps), e.inner, under ? `${under} / ${e.label}` : e.label, 1)}</div>` : ''); };
const of = (d, name, label) => list_(d.problems).filter(p => p.part == name && (p.label || '') == label);
function stepRows(d, pens, steps, written, under = '', deep = 0) {
  const kinds = { fact: 'a fact on the way', case: 'a case', part: 'a part of the claim', end: 'the end' };
  // An explanation that goes by a theorem comes where it stands in the words: behind the step in front of it.
  const goes = new Map(); let last = -1;
  for (const e of written) { const k = steps.findIndex(s => s.label == e.label); if (k >= 0) last = k; else if (list_(d.goes).some(g => g.label == e.label)) goes.set(last, [...goes.get(last) || [], e]) }
  const behind = k => (goes.get(k) || []).map(e => goesRow(d, e, under, pens)).join('');
  const known = steps.map((s, k) => {
    const full = under ? `${under} / ${s.label}` : s.label, e = about_(written, s.label), p = of(d, 'Proof', full), own = e?.label == s.label;
    const inner = list_(s.inner).length ? (s.opens || own && list_(e.inner).length ? `<div class="rows sub">${stepRows(d, pens, s.inner, own ? list_(e.inner) : [], full, deep + 1)}</div>` : '') : '';
    return row(`<span class="lab">${esc(s.label)}</span><span>${kinds[s.kind]}</span>${s.says ? `<div class="lean">${pens.lean(s.says)}</div>` : ''}${brings(s, pens)}${uses(s)}${inner ? '' : list_(s.inner).length ? `<div class="by">${plural(s.inner.length, 'smaller step')} inside</div>` : ''}`, e, p, pens, { state: !e && !p.length ? s.needs ? 'untold' : 'plain' : undefined, with_: e && !own ? e.label : '' }) + inner + behind(k);
  });
  const gone = goneOf(written, [...steps.map(s => s.label), ...list_(d.goes).map(g => g.label)]).map(e => row('<p class="gap wrong">The proof has no such step.</p>', e, of(d, 'Proof', under ? `${under} / ${e.label}` : e.label), pens));
  return behind(-1) + known.join('') + gone.join('');
}
const withOf = (l, label) => { const e = about_(l, label); return e && e.label != label ? e.label : '' };
const wayRows = (d, pens) => list_(d.ways).map(w => row(`<span class="lab">${pens.lean(w.label)}</span>${w.again ? '<span>calls itself</span>' : ''}<div class="lean"><span class="by">gives</span> ${pens.lean(w.gives)}</div>`, about_(entries(d, 'Ways'), w.label), of(d, 'Ways', w.label), pens, { with_: withOf(entries(d, 'Ways'), w.label) })).join('')
  + goneOf(entries(d, 'Ways'), list_(d.ways).map(w => w.label)).map(e => row('<p class="gap wrong">The function has no such way.</p>', e, of(d, 'Ways', e.label), pens)).join('');
const condRows = (d, pens) => list_(d.conds).map(c => row(`<span class="lab">${esc(c.name)}</span><div class="lean">${pens.lean(c.says)}</div>`, about_(entries(d, 'If'), c.name), of(d, 'If', c.name), pens, { with_: withOf(entries(d, 'If'), c.name) })).join('')
  + goneOf(entries(d, 'If'), list_(d.conds).map(c => c.name)).map(e => row('<p class="gap wrong">The claim has no such condition.</p>', e, of(d, 'If', e.label), pens)).join('');

/* ---- what one claim says, and how its proof goes */
const both = (lean, math, pens) => `<div class="two"><div><h4>In Lean</h4><pre>${pens.lean(lean)}</pre></div><div><h4>In math</h4>${math ? `<p class="math">${pens.math(math)}</p>` : '<p class="gap">Nobody has written the math.</p>'}</div></div>`;
const general = d => list_(d.problems).filter(p => !p.label && !['Proof', 'Ways', 'If', 'Examples', 'Refuses'].includes(p.part) || !p.label && ['Proof'].includes(p.part) && !list_(d.steps).length);
const english = (d, pens) => {
  const says = [text(d, 'English') && `<p>${words(cap(text(d, 'English')), pens)}</p>`, text(d, 'Goal') && `<p><b>Why our goal needs it:</b> ${words(text(d, 'Goal'), pens)}</p>`, text(d, 'Extra') && `<p><b>What it's for:</b> ${words(text(d, 'Extra'), pens)}</p>`].filter(Boolean).join('');
  return `<div class="words hand">${says}</div>${general(d).map(p => `<p class="gap${p.wrong ? ' wrong' : ''}" style="margin-top:12px">${words(p.text)}</p>`).join('')}`;
};
const axioms = l => !list_(l).length ? 'no axiom at all' : l.length == 3 && ['propext', 'Classical.choice', 'Quot.sound'].every(a => l.includes(a)) ? "Lean's own three axioms and no others" : l.map(a => `<code>${esc(a)}</code>`).join(', ');
const canHold = x => list_(x.conds).length ? x.someCase ? `Lean checked that all of this can hold together, for example with <span class="lean">${esc(x.someCase)}</span>. So the claim isn't empty.` : 'Lean found no example by itself where all of this holds. That doesn\'t mean that there\'s none.' : '';
const end = (d, pens) => { const l = part(d, 'Proof')?.last; return l ? `<div class="words hand" style="margin:18px 0 6px">${l.split('\n\n').map(x => `<p>${words(cap(x), pens)}</p>`).join('')}</div>` : '' };
function claim(d, whole) {
  helper = !!d.private;
  const pens = pensOf(d), conds = condRows(d, pens), steps = list_(d.steps), one = steps.length == 1 && !entries(d, 'Proof').length, refuses = entries(d, 'Refuses');
  const plan = text(d, 'Proof');
  return `${both(d.code, text(d, 'Math'), pens)}${english(d, pens)}
${conds ? `<div class="conds"><h4>It only counts if</h4><div class="rows" style="margin-top:0">${conds}</div><p class="note">${canHold(d)}</p></div>` : ''}
<div class="conds"><h4>The proof</h4>${plan && !one ? `<div class="words hand" style="margin:0 0 16px"><p>${words(cap(plan), pens)}</p></div>` : ''}${one ? `<div class="rows" style="margin-top:0">${row(`<div class="lean" style="margin-top:0">${pens.lean(steps[0].says)}</div>${uses(steps[0])}`, plan ? { why: plan } : null, of(d, 'Proof', ''), pens)}</div>` : steps.length ? `<div class="rows" style="margin-top:0">${stepRows(d, pens, steps, entries(d, 'Proof'))}</div>` : ''}
${end(d, pens)}
<p class="note">Lean's checker has accepted this proof. It rests on ${axioms(d.axioms)}.</p></div>
${refuses.length ? `<div class="conds"><h4>Wrong code that this claim turns down</h4><div class="rows" style="margin-top:0">${refuses.map(e => row(`<span class="lab">${esc(e.label)}</span><div class="lean">Lean has a proof that this same claim is false for that code.</div>`, e, of(d, 'Refuses', e.label), pens, { reason: false })).join('')}</div></div>` : ''}${examples(d, pens)}`;
}
const examples = (d, pens) => { const all = list_(d.doc.blocks), l = all.filter(b => !b.plain), plain = all.filter(b => b.plain).map(b => `<div class="block"><pre>${pens.lean(b.code)}</pre></div>`).join(''); return (plain ? `<div class="conds"><h4>How it looks</h4>${plain}</div>` : '') + ( l.length ? `<div class="conds"><h4>Examples, tried just now</h4>${l.map(b => `<div class="block${b.refused ? ' refused' : ''}"><pre>${pens.lean(b.code)}</pre><p class="res${b.ok ? '' : ' bad'}">${b.ok ? b.refused ? `✓ Lean refuses this, as it should: ${esc(b.refused)}` : '✓ Lean says yes' : `✕ ${esc(b.said || (b.refused ? "Lean takes this, and it shouldn't" : ''))}`}</p></div>`).join('')}</div>` : '') };

/* ---- machine code */
const ARGS = { 'x86-64': ['rdi', 'rsi', 'rdx', 'rcx', 'r8', 'r9'], Arm: ['x0', 'x1', 'x2', 'x3', 'x4', 'x5', 'x6', 'x7'] }, GIVES = { 'x86-64': 'rax', Arm: 'x0' };
let chip = 'x86-64', hex = false;
function mark(html, spans) {
  const cuts = [...new Set(spans.flat())].sort((a, b) => a - b); let n = 0, out = '';
  for (const m of html.matchAll(/(<[^>]*>)|((?:&#\d+;|[^<&])+)/g)) {
    if (m[1]) { out += m[1]; continue }
    const l = m[2].match(/&#\d+;|[^]/gu);
    for (let i = 0; i < l.length;) {
      const next = cuts.find(c => c > n) ?? Infinity, k = Math.min(l.length - i, next - n), t = l.slice(i, i + k).join(''), s = spans.findIndex(([a, b]) => a <= n && n < b);
      out += s < 0 ? t : `<i class="pc t${s % 8}" data-p="${s}">${t}</i>`; n += k; i += k;
    }
  }
  return out;
}
const pieces = d => { const m = new Map(); for (const c of list_(d.machine)) for (const p of list_(c.programs)) for (const s of list_(p.steps)) if (s[3].length) m.set(s[3].at(-1).join(), s[3].at(-1)); return [...m.values()].sort((a, b) => a[0] - b[0]) };
function machine(d) {
  const pens = pensOf(d), all = pieces(d), c = d.machine.find(m => m.chip == chip) || d.machine[0], num = s => s?.[3].length ? all.findIndex(p => p.join() == s[3].at(-1).join()) : -1, tint = n => n < 0 ? '' : ` t${n % 8}" data-p="${n}`;
  const args = list_(c.programs?.[0]?.args);
  const steps = list_(c.programs).map(p => `<div class="fnl">${esc(last(p.name))}</div>` + p.steps.map(s => `<div class="st${tint(num(s))}" style="padding-left:${12 + s[0] * 20}px">${pens.lean(s[1].replace(/\bcall \S*\.(\S+)/, 'call $1'))}</div>`).join('')).join('');
  const code = list_(c.programs).map(p => {
    const to = [...new Set(p.lines.map(l => l[4]).filter(a => a > 0))].sort((a, b) => a - b), names = new Map(to.map((a, i) => [a, `L${i + 1}`])), starts = new Map(list_(p.starts).map((a, i) => [a, last(p.calls[i])]));
    return `<div class="fnl">${esc(last(p.name.replace(/\.arm$/, '')))}:</div>` + p.lines.map(([s, a, h, w, goes]) => `${names.has(a) ? `<div class="lbl">${names.get(a)}:</div>` : ''}<div class="ln${tint(num(p.steps[s]))}"><span class="at">${a}</span><span class="hex">${h.replace(/(..)(?=.)/g, '$1 ')}</span><span class="as">${goes == null ? esc(w).replace(/^(\S+)/, '<b>$1</b>') : `<b>${esc(w.split(' ')[0])}</b> ${esc(goes == 0 ? last(p.name.replace(/\.arm$/, '')) : starts.get(goes) || names.get(goes))}`}</span></div>`).join('');
  }).join('');
  return `<div class="chips" role="group" aria-label="Which chip">${d.machine.map(m => `<button type="button" data-chip="${m.chip}" aria-pressed="${m == c}">${m.chip}</button>`).join('')}<label><input type="checkbox" id="hex"${hex ? ' checked' : ''}> Show the bytes</label></div>
<div id="lights"><div class="two" style="grid-template-columns:minmax(0,1fr)"><div><h4>Point at a part of the function to see its instructions</h4><pre id="src">${mark(pens.lean(d.code), all)}</pre></div></div>
<div class="code${hex ? ' hexed' : ''}"><div><h4>The steps in between</h4><div class="list">${steps}</div></div><div><h4>${c.chip}: ${args.map((n, i) => `${esc(n)} in ${ARGS[c.chip][i]}`).join(', ')}, the answer in ${GIVES[c.chip]}</h4><div class="list">${code}</div></div></div></div>
<p class="note">Put together, these instructions are exactly the bytes that the claim is about. The tool stops if they aren't. A color means that the proof ties this step to that one place in the function.</p>
<div class="claim"><h3>What the compiler proved about these bytes</h3><p class="of">${esc(c.claim)}, made by <span class="lean">compile_def</span></p><pre style="margin-top:12px">${pens.lean(c.says)}</pre><div class="rows">${list_(c.conds).map(k => `<div class="row"><div><span class="lab">${esc(k.name)}</span><div class="lean">${pens.lean(k.says)}</div></div><div class="seam"><i>✓</i></div><div><p>${words(k.words || 'The tool has no words for this one.')}</p></div></div>`).join('')}</div><p class="note">${canHold(c)}</p><p class="note">${words(c.trusts.split('\n')[0].replace(/'/g, '`').replace(/`s\b/g, "'s"))}</p></div>`;
}
function lights() {
  const box = $('lights'); if (!box) return; const on = n => { box.classList.toggle('lit', n != null); for (const e of box.querySelectorAll('[data-p]')) e.classList.toggle('on', e.dataset.p == n) }; let held = null;
  box.onpointerover = e => { if (e.pointerType == 'touch') return; on(e.target.closest('[data-p]')?.dataset.p ?? held) }; box.onpointerleave = () => on(held);
  box.onclick = e => { const p = e.target.closest('[data-p]')?.dataset.p ?? null; held = p == held ? null : p; on(held) };
}

/* ---- the map around one item */
function map(d) {
  const me = at.get(d.name), x = LIST[me], down = [...new Set([...list_(x.says), ...list_(x.uses)])].filter(i => i != me), up = LIST.map((y, i) => i).filter(i => i != me && (list_(LIST[i].says).includes(me) || list_(LIST[i].uses).includes(me)));
  if (!down.length && !up.length) return '';
  const some = (l, k) => l.slice(0, 9).map(i => `<a class="node${LIST[i].kind == 'theorem' ? ' claim_' : ''}" data-side="${k}" data-in="${k == 'up' ? list_(LIST[i].says).includes(me) : list_(x.says).includes(i)}" href="#${key(LIST[i].name)}">${esc(LIST[i].name.replace(/^(LeanLean|Tests)\./, ''))}<small>${LIST[i].kind == 'theorem' ? 'claim' : LIST[i].kind}</small></a>`).join('') + (l.length > 9 ? `<p class="note">and ${l.length - 9} more</p>` : '') || '<p class="note">Nothing in this project.</p>';
  return `<h2>What rests on what</h2><p class="lead">Lean gives these links. A solid line means that you need the one to know what the other says, and a dashed line that only the proof or the body mentions it. Claims have a green border.</p>
<div class="map" id="map"><svg aria-hidden="true"></svg><div><h4>It rests on</h4>${some(down, 'down')}</div><div><span class="node me">${esc(last(d.name))}<small>${d.kind == 'theorem' ? 'claim' : d.kind}</small></span></div><div><h4>These rest on it</h4>${some(up, 'up')}</div></div>`;
}
function wires() {
  const m = $('map'); if (!m) return; const b = m.getBoundingClientRect(), me = m.querySelector('.me').getBoundingClientRect(), y = me.top + me.height / 2 - b.top;
  m.querySelector('svg').innerHTML = [...m.querySelectorAll('a.node')].map(a => { const r = a.getBoundingClientRect(), up = a.dataset.side == 'up', x1 = (up ? me.right : r.right) - b.left, x2 = (up ? r.left : me.left) - b.left, y1 = up ? y : r.top + r.height / 2 - b.top, y2 = up ? r.top + r.height / 2 - b.top : y, k = (x1 + x2) / 2; return `<path d="M${x1} ${y1}C${k} ${y1} ${k} ${y2} ${x2} ${y2}"${a.dataset.in == 'true' ? '' : ' stroke-dasharray="5 5"'}/>` }).join('');
}
const trust = d => { const l = list_(d.trusted).map(i => H.trusted[i]); return l.length ? `<h2>What you still have to trust</h2><p class="lead">Nobody can prove these. The list isn't guessed: a claim rests on our description of a chip, for example, if nobody can say what the claim means without it.${d.read ? ` To read ${d.kind == 'theorem' ? 'this claim' : 'the claims about its code'} down to the bottom, you go through ${plural(d.read, 'definition')}.` : ''}</p><ul class="trust">${l.map(t => `<li><div><h3>${esc(t.name)}</h3>${list_(t.defs).length ? `<span class="defs">${t.defs.map(esc).join('<br>')}</span>` : ''}</div><div class="hand"><p>${words(t.does)}</p><p><b>If it's wrong:</b> ${words(t.wrong)}</p>${t.tested ? `<p><b>How it's tested:</b> ${words(t.tested)}</p>` : ''}</div></li>`).join('')}</ul>` : '' };

/* ---- does it all fit? */
function count(l) {
  const c = { ways: [0, 0], steps: [0, 0], conds: [0, 0], examples: [0, 0], refuses: [0, 0], wrong: 0, missing: 0 };
  const go = (s, w, d, under) => { for (const x of s) { const e = about_(w, x.label), full = under ? `${under} / ${x.label}` : x.label; const bad = of(d, 'Proof', full).length; if (e || bad) { c.steps[1]++; if (!bad) c.steps[0]++ } if (x.opens && !under || e?.inner) go(list_(x.inner), e?.label == x.label ? list_(e.inner) : [], d, full) }
    for (const e of w) if (list_(e.inner).length && !s.some(x => x.label == e.label)) go(list_(list_(d.goes).find(g => g.label == e.label)?.steps), e.inner, d, under ? `${under} / ${e.label}` : e.label);
    for (const e of w) for (const l of [e.label, ...list_(e.also)]) if (!s.some(x => x.label == l)) { c.steps[1]++; if (!of(d, 'Proof', under ? `${under} / ${l}` : l).length) c.steps[0]++ } };
  for (const d of l) {
    c.wrong += list_(d.problems).filter(p => p.wrong).length; c.missing += list_(d.problems).filter(p => !p.wrong).length;
    for (const w of list_(d.ways)) { c.ways[1]++; if (!of(d, 'Ways', w.label).length) c.ways[0]++ }
    for (const w of list_(d.conds)) { c.conds[1]++; if (!of(d, 'If', w.name).length) c.conds[0]++ }
    if (list_(d.steps).length == 1 && !entries(d, 'Proof').length) { c.steps[1]++; if (text(d, 'Proof')) c.steps[0]++ } else go(list_(d.steps), entries(d, 'Proof'), d, '');
    for (const b of list_(d.doc.blocks)) { c.examples[1]++; if (b.ok) c.examples[0]++ }
    for (const e of entries(d, 'Refuses')) { c.refuses[1]++; if (!of(d, 'Refuses', e.label).length) c.refuses[0]++ }
  }
  return c;
}
function fits(l) {
  if (l.every(d => d.private && !list_(d.problems).length)) return '<section class="fits" style="grid-template-columns:1fr"><div><b>A helper that only its own file can use, so it can do without words.</b></div></section>';
  const c = count(l.filter(d => !d.private || list_(d.problems).length)), line = ([a, b], s) => b ? `<li class="${a == b ? '' : 'missing'}">${s(a, b)}</li>` : '';
  return `<section class="fits"><div><b>${c.wrong ? `${plural(c.wrong, 'thing')} in the words ${c.wrong == 1 ? "doesn't" : "don't"} fit the Lean.` : l.every(d => !d.docs) ? 'It has no words yet.' : c.missing ? `The words that are here fit, and ${plural(c.missing, 'more is', 'more are')} missing.` : 'The words line up with the Lean, step by step.'}</b><ul>
${line(c.ways, (a, b) => `${a} of ${plural(b, 'way')} through the function ${b == 1 ? 'has' : 'have'} an explanation and a reason`)}${line(c.steps, (a, b) => `${a} of ${plural(b, 'step')} in the proofs ${b == 1 ? 'has' : 'have'} an explanation and a reason`)}${line(c.conds, (a, b) => `${a} of ${plural(b, 'condition')} explained`)}${line(c.examples, (a, b) => `${a} of ${plural(b, 'example')} ran and held`)}${line(c.refuses, (a, b) => `${a} of ${plural(b, 'piece')} of wrong code turned down by this same claim`)}${c.wrong ? `<li class="wrong">${plural(c.wrong, 'thing')} to put right, marked below</li>` : ''}</ul></div>
<div class="key"><span class="hand">Handwriting is what somebody wrote. The tool can see that it's about the right step, but not if it's true.</span><span class="lean">Type comes from Lean: the finished build, after its proof checker said yes.</span></div></section>`;
}
const num = s => s == null ? 'not said' : s == '0' ? 'none' : /^\d+$/.test(s) ? plural(+s, 'byte') : `<span class="lean">${esc(s)}</span>`;
const stats = d => {
  const m = list_(d.machine); if (!m.length) return ''; const line = (what, f) => `<tr><th>${what}</th>${m.map(x => `<td>${f(x)}</td>`).join('')}</tr>`;
  return `<table class="stats"><thead><tr><th></th>${m.map(x => `<th>${x.chip}</th>`).join('')}</tr></thead><tbody>${line('Machine code', x => num(x.cost?.bytes))}${line('Instructions', x => list_(x.programs).reduce((a, p) => a + p.lines.length, 0))}${line('Stack, at most', x => num(x.cost?.stack))}${line('New memory, at most', x => num(x.cost?.room))}${line('Conditions', x => list_(x.conds).length || 'none')}${line('C that it trusts', x => /trusts this code/.test(x.trusts) ? words(x.trusts.split('proof: ')[1]?.split('\n')[0] || 'some') : 'none')}${line('Rests on', x => axioms(x.axioms))}</tbody></table>`;
};

/* ---- a page */
let shown = null;
async function page(n) {
  const d = first = await load(n), near = (await Promise.all(list_(d.about).filter(a => at.has(a)).slice(0, 12).map(load))).sort((a, b) => list_(a.uses).includes(b.name) ? 1 : list_(b.uses).includes(a.name) ? -1 : 0), pens = pensOf(d), theorem = d.kind == 'theorem', x = LIST[at.get(n)];
  const about = theorem ? [] : near; helper = !!d.private;
  document.title = `${last(n)} · ${H.name} proofs`;
  const chipOf = a => /\bArm\b/.test(a.name) ? ' on Arm' : /\bX86\b/.test(a.name) ? ' on x86-64' : '';
  $('main').innerHTML = `<h1>${esc(last(n))}<small>${theorem ? 'claim' : d.kind}</small></h1><p class="where">${esc(n)} · ${source(d)}</p>
${d.doc.first ? `<p class="first hand">${words(d.doc.first.split('\n\n')[0], pens)}</p>` : ''}${fits([d, ...about])}${stats(d)}
${theorem ? `<h2>What it says, and why it's true</h2>${claim(d)}` : `<h2>What it is</h2>${both(d.code, text(d, 'Math'), pens)}${english(d, pens)}${examples(d, pens)}
${list_(d.ways).length ? `<h2>Step by step</h2><p class="lead">These are all the ways that the function can go. On the left is what Lean has. On the right is what somebody wrote about it.</p><div class="rows">${wayRows(d, pens)}</div>` : ''}
${about.length ? `<h2>What's proved about it</h2>${about.map(a => `<section class="claim"><h3>${link(a.name, esc(last(a.name)))}${chipOf(a)}</h3>${a.doc.first ? `<p class="hand">${words(a.doc.first.split('\n\n')[0])}</p>` : ''}${claim(a)}</section>`).join('')}` : d.kind == 'function' ? `<h2>What's proved about it</h2><p class="note">${list_(d.machine).length || list_(d.claims).length ? 'Only what the compiler proved about its code, below. Nobody has proved that the function itself is the right one.' : 'Nothing. Nobody has proved anything about this function.'}</p>` : ''}
${!theorem && part(d, 'Proof') ? `<h2>Why its machine code is right</h2><div class="words hand" style="margin:0 0 16px"><p>${words(cap(text(d, 'Proof')), pens)}</p></div>${list_(d.claims).map(([n, says]) => `<div class="lean" style="margin:0 0 16px">${pens.lean(says)}</div>`).join('')}${entries(d, 'Proof').length ? `<div class="rows" style="margin-top:0">${stepRows(d, pens, [], entries(d, 'Proof'))}</div>` : ''}${end(d, pens)}` : ''}
${list_(d.machine).length ? `<h2>The machine code</h2><div id="machine">${machine(d)}</div>` : ''}`}
${map(d)}${trust(d)}`;
  shown = d; lights(); wires();
}
function home() {
  document.title = `${H.name} proofs`; shown = null;
  const by = new Map(); for (const x of LIST) { const k = dir(x); if (!by.has(k)) by.set(k, []); by.get(k).push(x) }
  const helpers = LIST.filter(x => x.private && !x.wrong).length, done = l => l.filter(x => !x.wrong && !x.missing && !x.private).length, wrong = LIST.filter(x => x.wrong), claims = LIST.filter(x => x.kind == 'theorem'), chips = LIST.filter(x => list_(x.chips).length);
  $('main').innerHTML = `<p class="big">${plural(claims.length, 'claim')}, next to their proofs.</p>${H.goal ? `<p class="goal hand"><b>What all of this is for:</b> ${words(H.goal)}</p>` : ''}
<section class="fits"><div><b>${plural(LIST.length, 'thing')} that somebody wrote in Lean</b><ul><li>${plural(done(LIST), 'has', 'have')} all their words, and the words line up</li><li class="missing">${plural(LIST.length - done(LIST) - helpers - wrong.length, 'still lacks', 'still lack')} some</li>${helpers ? `<li>${plural(helpers, 'is a helper', 'are helpers')} that only one file uses, and ${helpers == 1 ? 'needs' : 'need'} none</li>` : ''}${wrong.length ? `<li class="wrong">${plural(wrong.length, 'has', 'have')} words that don't fit</li>` : ''}<li>${plural(chips.length, 'function')} with proved machine code</li></ul></div>
<div class="key"><span class="hand">Handwriting is what somebody wrote. The tool can see that it's about the right step, but not if it's true.</span><span class="lean">Type comes from Lean: the finished build, after its proof checker said yes.</span></div></section>
${H.first ? `<h2>Start here</h2><div class="chips">${H.first.filter(n => at.has(n)).map(n => `<a class="node" href="#${key(n)}">${esc(n)}<small>${LIST[at.get(n)].kind == 'theorem' ? 'claim' : LIST[at.get(n)].kind}</small></a>`).join('')}</div>` : ''}
${wrong.length ? `<h2>Words that don't fit</h2><div class="chips">${wrong.map(x => `<a class="node" href="#${key(x.name)}">${esc(x.name)}</a>`).join('')}</div>` : ''}
<h2>File by file</h2><div class="scroll"><table class="table"><thead><tr><th>Files</th><th>With all their words</th><th>Things that need some</th></tr></thead><tbody>${[...by].map(([k, l]) => [k, l.filter(x => !x.private)]).filter(([, l]) => l.length).map(([k, l]) => `<tr><td>${esc(k)}</td><td><span class="meter"><i style="width:${100 * done(l) / l.length}%"></i></span>${done(l)}</td><td>${l.length}</td></tr>`).join('')}</tbody></table></div>
<h2>What gets checked</h2><div class="lead" style="display:grid;gap:10px"><p>Every step of a proof needs an explanation and a reason. The steps come out of the proof that Lean checked: a named fact, a case, a part of the claim, and the end. One that follows by plain logic needs no words, and the page says so. A step inside of another one can do without them too. If nobody has explained it, the page says that.</p><p>The same goes for each way through a function, and each condition of a claim. An explanation for a step that isn't there any more is an error.</p><p>Not in the list: what Lean or a command wrote by itself, like the proof that <span class="lean">compile_def</span> makes. Those stand on the page of their function. Things without a name, like an <span class="lean">example</span>, aren't in it either.</p></div>`;
}

/* ---- the list on the left */
function side() {
  const q = $('find').value.trim().toLowerCase(), lacking = $('lacking').checked, now = named(location.hash.slice(1)), by = new Map();
  for (const x of LIST) { if (q && !x.name.toLowerCase().includes(q) || lacking && !x.wrong && !x.missing) continue; const k = x.module; if (!by.has(k)) by.set(k, []); by.get(k).push(x) }
  $('list').innerHTML = [...by].map(([k, l]) => `<details${q || l.some(x => x.name == now) || by.size < 6 ? ' open' : ''}><summary>${esc(k)}<small>${l.length}</small></summary><ul>${l.slice(0, 300).map(x => `<li><a href="#${key(x.name)}"${x.name == now ? ' aria-current="page"' : ''}><span class="dot${x.wrong ? ' wrong' : x.missing ? ' missing' : ''}"></span>${esc(last(x.name))}</a></li>`).join('')}</ul></details>`).join('') || '<p class="note">Nothing has that in its name.</p>';
}
async function go() {
  const n = named(location.hash.slice(1)); $('side').classList.remove('open'); $('open').setAttribute('aria-expanded', false); side(); $('side').querySelector('[aria-current]')?.scrollIntoView({ block: 'center' }); scrollTo(0, 0);
  try { if (at.has(n)) await page(n); else home() } catch (e) { console.error(e); $('main').innerHTML = `<p class="gap wrong">This page didn't load: ${esc(e.message)}. Make the explorer again.</p>` }
}
$('name').textContent = `${H.name} proofs`;
$('version').textContent = [H.commit && `version ${H.commit.slice(0, 7)}${H.changed ? ', with changes' : ''}`, H.lean && `Lean ${H.lean}`].filter(Boolean).join(' · ');
$('find').oninput = $('lacking').onchange = side;
$('open').onclick = () => { const on = $('side').classList.toggle('open'); $('open').setAttribute('aria-expanded', on); if (on) $('find').focus() };
$('main').addEventListener('click', e => { const b = e.target.closest('[data-chip]'); if (b) { chip = b.dataset.chip; $('machine').innerHTML = machine(shown); lights(); $('machine').querySelector(`[data-chip="${chip}"]`).focus() } });
$('main').addEventListener('change', e => { if (e.target.id == 'hex') { hex = e.target.checked; $('machine').innerHTML = machine(shown); lights(); $('hex').focus() } });
addEventListener('hashchange', go); addEventListener('resize', wires); document.fonts?.ready.then(wires); go();
