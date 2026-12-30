/* What a note shows once it's opened wide: each way through the function or each step of the proof next to its explanation, and the machine code.
 *
 * The proof explorer in `explorer/` makes the data, one file for each thing in `pages/`, out of the finished build. What Lean has stands on the left, and what somebody wrote about it on the right.
 * If there are no words for a step, this says so. */
let esc, txt, colors, low, has;
const some = x => x || [], part = (d, n) => some(d.doc?.parts).find(p => p.name == n), text = (d, n) => part(d, n)?.text || '', entries = (d, n) => some(part(d, n)?.entries);
const cap = s => s ? s[0].toUpperCase() + s.slice(1) : s, last = n => n.split('.').pop(), short = n => n.replace(/^(Tests|LeanLean)\./, '');
const of = (d, name, label) => some(d.problems).filter(p => p.part == name && (p.label || '') == label), about = (l, label) => l.find(e => e.label == label || e.also?.includes(label));
/** Every name keeps its color from the function down to the last claim about it. */
let first = null, bare = false;
const pens = d => colors(d.code || '', text(d, 'Math'), first && d != first ? pens(first).names : undefined);
/** A name from Lean, as a link if it has a note. */
const name = n => { const k = has(n); return k ? `<a href="#${k}">${esc(short(n))}</a>` : esc(short(n)) };

/** What's missing here, for somebody who reads it. How to put it right is what the tool says in the build. */
const GAPS = { Ways: 'Nobody has explained this one yet.', If: 'Nobody has explained this condition yet.', Proof: 'Nobody has explained this step yet.', Goal: 'Nobody has written yet what it\'s for.' };
const gap = p => `<p class="gap">${p.wrong ? 'The words here don\'t fit the Lean any more.' : GAPS[p.part] || 'Nobody has written about this one yet.'}</p>`;
/** What Lean has, and what somebody wrote about it. */
function row(lean, e, problems, c, inner = '', again = '') {
  const gaps = problems.map(gap).filter((x, i, l) => l.indexOf(x) == i).join('');
  const words = again ? `<p class="note">It goes with “${esc(again)}”, above.</p>` : e ? `<p>${e.says ? `<b>${txt(cap(e.says), c)}</b> ` : ''}${e.why ? txt(cap(e.why), c) : ''}</p>${e.math ? `<div class="pair">${e.code ? `<pre>${c.lean(e.code)}</pre>` : ''}<p class="m">${low(c.math(e.math))}</p></div>` : ''}` : '';
  return `<li><div class="step"><div class="has">${lean}</div><div>${words}${gaps}${words || gaps || bare ? '' : '<p class="note">It follows from what\'s there already, so it needs no words.</p>'}</div></div>${inner}</li>`;
}
const again = (e, label) => e && e.label != label ? e.label : '';
const ways = d => { const c = pens(d), l = entries(d, 'Ways'); return some(d.ways).length ? `<ol class="told2">${d.ways.map(w => row(`<p class="lab">${w.label == 'else' ? 'in every other case' : `if ${c.lean(w.label)}`}</p><pre>${c.lean(w.gives)}</pre>${w.again ? '<p class="note">It calls itself.</p>' : ''}`, about(l, w.label), of(d, 'Ways', w.label), c, '', again(about(l, w.label), w.label))).join('')}</ol>` : '' };
const KINDS = { fact: 'a fact on the way', case: 'a case', part: 'a part of the claim', end: 'the end' };
function steps(d, c, l, words, under = '') {
  return `<ol class="told2">${l.map(s => {
    const full = under ? `${under} / ${s.label}` : s.label, e = about(words, s.label), own = e?.label == s.label;
    const brings = some(s.brings).filter(([, t]) => !/^(Nat|Int|Bool|\w*Word|UInt\d+)$/.test(t)), uses = some(s.uses);
    return row(`<p class="lab">${esc(s.label)}<span class="kind">, ${KINDS[s.kind] || 'a step'}</span></p>${s.says ? `<pre>${c.lean(s.says)}</pre>` : ''}${brings.length ? `<p class="with">It may use ${brings.map(([n, t]) => `<code>${n ? `<b>${esc(n)}</b> : ` : ''}${c.lean(t)}</code>`).join(' ')}</p>` : ''}${uses.length ? `<p class="with">It goes by ${uses.map(n => `<code>${name(n)}</code>`).join(' ')}</p>` : ''}`,
      e, of(d, 'Proof', full), c, some(s.inner).length && (s.opens || own && e.inner?.length) ? steps(d, c, s.inner, own ? some(e.inner) : [], full) : '', again(e, s.label));
  }).join('')}</ol>`;
}
/** One claim: what it says, and how its proof goes. */
export function claim(d, link) {
  bare = !d.docs; const chip = /\.X86\./.test(d.name) ? ' on x86-64' : /\.Arm\./.test(d.name) ? ' on Arm' : '';
  const c = pens(d), conds = some(d.conds), all = some(d.steps), one = all.length == 1 && !entries(d, 'Proof').length, plan = text(d, 'Proof'), end = part(d, 'Proof')?.last, general = some(d.problems).filter(p => !p.label && p.part != 'Proof');
  return `<section class="claim2"><h5>${txt(d.doc?.first?.split('\n\n')[0] || `\`${last(d.name)}\`${chip}`, c)}</h5>
<div class="both"><div><h4>In Lean</h4><pre tabindex="0">${c.lean(d.code)}</pre><p class="src">${link(d)}</p></div><div><h4>In math</h4>${text(d, 'Math') ? `<p class="m">${low(c.math(text(d, 'Math')))}</p>` : '<p class="gap">Nobody has written the math yet.</p>'}${text(d, 'English') ? `<h4>In plain English</h4><p class="en">${txt(cap(text(d, 'English')), c)}</p>` : ''}</div></div>
${general.filter(p => p.part != 'Math' && p.part != 'If').map(gap).join('')}${text(d, 'Goal') || text(d, 'Extra') ? `<p><b>${text(d, 'Goal') ? 'How our goal needs it.' : 'What it\'s there for.'}</b> ${txt(cap(text(d, 'Goal') || text(d, 'Extra')), c)}</p>` : ''}
${conds.length ? `<h4>It only counts if</h4><ol class="told2">${conds.map(k => row(`<p class="lab">${esc(k.name)}</p><pre>${c.lean(k.says)}</pre>`, about(entries(d, 'If'), k.name), of(d, 'If', k.name), c, '', again(about(entries(d, 'If'), k.name), k.name))).join('')}</ol>` : ''}
${all.length ? `<h4>Its proof, step by step</h4>${plan && !one ? `<p>${txt(cap(plan), c)}</p>` : ''}${one ? `<ol class="told2">${row(`<pre>${c.lean(all[0].says)}</pre>`, plan ? { why: plan } : null, of(d, 'Proof', ''), c)}</ol>` : steps(d, c, all, entries(d, 'Proof'))}` : ''}${end ? `<p>${txt(cap(end), c)}</p>` : ''}</section>`;
}
/** Does everything on this note have its words? */
const state = l => l.some(d => some(d.problems).length) ? '<p class="state">Some explanations are still missing here. Each place says so.</p>' : '<p class="state full2">Every step here has its explanation, and the build checks that each one is about the right step.</p>';
const examples = (d, c) => { const l = some(d.doc?.blocks).filter(b => !b.plain); return l.length ? `<h4>Examples that the build tries</h4>${l.map(b => `<pre tabindex="0">${c.lean(b.code)}</pre>`).join('')}` : '' };

/** The wide part of a function's note. `near` has the claims about it that a person wrote. */
export function wide(d, near, code, tools) {
  ({ esc, txt, colors, low, has } = tools); first = d; bare = !d.docs; const c = pens(d), w = ways(d), trusted = tools.trusts;
  const parts = [['w-steps', 'Step by step', w ? `<p>These are all the ways that the function can go.</p>${w}` : ''],
    ['w-claims', 'What\'s proved about it', near.length ? near.map(x => claim(x, tools.source)).join('') : '<p>Only what the compiler proved about its machine code, below. Nobody has proved that the function itself is the right one.</p>'],
    ['w-code', 'Its machine code', code ? '<div class="codein"></div>' : ''],
    ['w-trust', 'What you still have to trust', trusted]].filter(p => p[2]);
  return `${state([d, ...near])}<nav class="chips jump" aria-label="On this note">${parts.map(([id, t]) => `<button type="button" data-jump="${id}">${t}</button>`).join('')}</nav>
${parts.map(([id, t, h]) => `<section id="${id}"><h4 class="told" tabindex="-1">${t}</h4>${h}${id == 'w-steps' ? examples(d, c) : ''}</section>`).join('')}`;
}
