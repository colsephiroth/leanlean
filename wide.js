/* What a note shows once it's opened wide: each way through the function or each step of the proof next to its explanation, and the machine code.
 *
 * The proof explorer in `explorer/` makes the data out of the finished build, and notes.py puts it into `pages/`, one file for each Lean file. What Lean has stands on the left, and what somebody wrote about it on the right.
 * If there are no words for a step, this says so.
 * Nothing is told twice: where a proof goes the same ways as its function, a step has both, and a claim about the code stands with the code. */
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
/** What Lean has, and what somebody wrote about it. With `needs`, the step goes by something else. Inside of another step nobody has to explain that, but it's no reason to say that there's nothing to explain. */
function row(lean, e, problems, c, inner = '', again = '', more = '', needs = false) {
  const gaps = problems.map(gap).filter((x, i, l) => l.indexOf(x) == i).join('');
  const words = again ? `<p class="note">It goes with “${esc(again)}”, above.</p>` : e ? `<p>${e.says ? `<b>${txt(cap(e.says), c)}</b> ` : ''}${e.why ? txt(cap(e.why), c) : ''}</p>${e.math ? `<div class="pair">${e.code ? `<pre>${c.lean(e.code)}</pre>` : ''}<p class="m">${low(c.math(e.math))}</p></div>` : ''}` : '';
  return `<li><div class="step"><div class="has">${lean}</div><div>${words}${more}${gaps}${words || gaps || bare ? '' : needs ? gap({ part: 'Proof' }) : '<p class="note">It follows from what\'s there already, so it needs no words.</p>'}</div></div>${inner}</li>`;
}
const again = (e, label) => e && e.label != label ? e.label : '';
const flat = t => (t || '').replace(/\s+/g, ' ');
const goes = (s, c) => some(s.uses).length ? `<p class="with">It goes by ${s.uses.map(n => `<code>${name(n)}</code>`).join(' ')}</p>` : '';
/** The ways through the function. With `claim`, each one also has the step of its proof, which begins with what the function gives there. Of that one's words only the reason shows, because what comes out is there already. */
function ways(d, claim) {
  const c = pens(d), l = entries(d, 'Ways');
  return `<ol class="told2">${some(d.ways).map((w, i) => {
    const e = about(l, w.label), s = claim?.steps[i], p = s && about(entries(claim, 'Proof'), s.label), gaps = s && claim.docs ? of(claim, 'Proof', s.label) : [], ih = some(s?.brings).filter(([n]) => /^ih/.test(n));
    const why = p?.why && !(e?.why || '').startsWith(p.why.replace(/\.$/, '')) ? `<p class="so"><b>In the proof:</b> ${txt(p.why, c)}</p>` : '';
    return row(`<p class="lab">${w.label == 'else' ? 'in every other case' : `if ${c.lean(w.label)}`}${s ? '<span class="kind">, this is to show</span>' : ''}</p><pre>${c.lean(s ? s.says : w.gives)}</pre>${s ? `${ih.length ? `<p class="with">We may count on ${ih.map(([n, t]) => `<code><b>${esc(n)}</b> : ${c.lean(t)}</code>`).join(' ')}</p>` : ''}${goes(s, c)}` : ''}`,
      e, [...of(d, 'Ways', w.label), ...gaps], c, '', again(e, w.label), why);
  }).join('')}</ol>`;
}
const KINDS = { fact: 'a fact on the way', case: 'a case', part: 'a part of the claim', end: 'the end' };
/** A proof can go by another claim, and tell that one's steps too. Then these come where the words have them: behind the step in front of them. */
function byClaim(d, c, e, under) {
  const l = [e.label, ...some(e.also)], g = l.map(x => some(d.goes).find(y => y.label == x)).filter(Boolean), full = under ? `${under} / ${e.label}` : e.label;
  return row(g.map(x => `<p class="lab">${name(x.name)}<span class="kind">, a claim that it goes by</span></p>${x.says ? `<pre>${c.lean(x.says.length > 700 ? x.says.slice(0, 700) + ' …' : x.says)}</pre>` : ''}`).join(''),
    e, l.flatMap(x => of(d, 'Proof', under ? `${under} / ${x}` : x)), c, some(e.inner).length ? steps(d, c, some(g[0]?.steps), e.inner, full) : '');
}
function steps(d, c, l, words, under = '') {
  const behind = new Map(); let k = -1;
  for (const e of words) { const i = l.findIndex(s => s.label == e.label); if (i >= 0) k = i; else if (some(d.goes).some(g => g.label == e.label)) behind.set(k, [...behind.get(k) || [], e]) }
  const after = i => some(behind.get(i)).map(e => byClaim(d, c, e, under)).join('');
  return `<ol class="told2">${after(-1)}${l.map((s, i) => {
    const full = under ? `${under} / ${s.label}` : s.label, e = about(words, s.label), own = e?.label == s.label;
    const brings = some(s.brings).filter(([, t]) => !/^(Nat|Int|Bool|\w*Word|UInt\d+)$/.test(t)), uses = some(s.uses);
    return row(`<p class="lab">${esc(s.label)}<span class="kind">, ${KINDS[s.kind] || 'a step'}</span></p>${s.says ? `<pre>${c.lean(s.says)}</pre>` : ''}${brings.length ? `<p class="with">It may use ${brings.map(([n, t]) => `<code>${n ? `<b>${esc(n)}</b> : ` : ''}${c.lean(t)}</code>`).join(' ')}</p>` : ''}${uses.length ? `<p class="with">It goes by ${uses.map(n => `<code>${name(n)}</code>`).join(' ')}</p>` : ''}`,
      e, of(d, 'Proof', full), c, some(s.inner).length && (s.opens || own && e.inner?.length) ? steps(d, c, s.inner, own ? some(e.inner) : [], full) : '', again(e, s.label), '', s.needs) + after(i);
  }).join('')}</ol>`;
}
const chipOf = d => /\.X86\./.test(d.name) ? ' on x86-64' : /\.Arm\./.test(d.name) ? ' on Arm' : '';
/** What a claim says, in Lean, in math and in English. */
function says(d, c, link, also = '') {
  const general = some(d.problems).filter(p => !p.label && !['Proof', 'Math', 'If'].includes(p.part)), goal = text(d, 'Goal') || text(d, 'Extra');
  return `<h5>${txt(d.doc?.first?.split('\n\n')[0] || `\`${last(d.name)}\``, c)}</h5>
<div class="both"><div><h4>In Lean</h4><pre tabindex="0">${c.lean(d.code)}</pre><p class="src">${link(d)}${also}</p></div><div>${text(d, 'Math') || d.docs ? '<h4>In math</h4>' : ''}${text(d, 'Math') ? `<p class="m">${low(c.math(text(d, 'Math')))}</p>` : d.docs ? '<p class="gap">Nobody has written the math yet.</p>' : general.map(gap).join('')}${text(d, 'English') ? `<h4>In plain English</h4><p class="en">${txt(cap(text(d, 'English')), c)}</p>` : ''}</div></div>
${d.docs ? general.map(gap).join('') : ''}${goal ? `<p><b>${text(d, 'Goal') ? 'How our goal needs it.' : 'What it\'s there for.'}</b> ${txt(cap(goal), c)}</p>` : ''}`;
}
const ends = (d, c) => { const end = part(d, 'Proof')?.last; return end ? `<p>${txt(cap(end), c)}</p>` : '' };
const conds = (d, c) => some(d.conds).length ? `<h4>It only counts if</h4><ol class="told2">${d.conds.map(k => row(`<p class="lab">${esc(k.name)}</p><pre>${c.lean(k.says)}</pre>`, about(entries(d, 'If'), k.name), of(d, 'If', k.name), c, '', again(about(entries(d, 'If'), k.name), k.name))).join('')}</ol>` : '';
const refuses = (d, c) => entries(d, 'Refuses').length ? `<h4>Wrong code that this claim turns down</h4><ul class="bad">${entries(d, 'Refuses').map(e => `<li>${txt(cap(e.says), c)}${e.why ? ' ' + txt(cap(e.why), c) : ''}</li>`).join('')}</ul>` : '';
/** One claim with a proof that goes its own way. The steps open under it. */
function claim(d, link) {
  bare = !d.docs; const c = pens(d);
  return `<section class="claim2">${says(d, c, link)}${some(d.steps).length || some(d.conds).length ? `<details><summary>${some(d.conds).length ? 'When it counts, and its proof, step by step' : 'Its proof, step by step'}</summary>${conds(d, c)}${some(d.steps).length ? `<h4>The proof</h4>${proof(d, c)}` : ''}</details>` : ''}${refuses(d, c)}</section>`;
}
/** How the proof goes. */
function proof(d, c) {
  const all = some(d.steps), one = all.length == 1 && !entries(d, 'Proof').length, plan = text(d, 'Proof');
  return `${plan && !one ? `<p>${txt(cap(plan), c)}</p>` : ''}${one ? `<ol class="told2">${row(`${all[0].says ? `<pre>${c.lean(all[0].says)}</pre>` : `<p class="lab">${esc(all[0].label)}<span class="kind">, ${KINDS[all[0].kind] || 'a step'}</span></p>`}${goes(all[0], c)}`, plan ? { why: plan } : null, of(d, 'Proof', ''), c, '', '', '', all[0].needs)}</ol>` : steps(d, c, all, entries(d, 'Proof'))}${ends(d, c)}`;
}
/** A claim about the machine code. The one for the other chip says the same about other bytes, so it only gets a link. */
function coded(l, link, made) {
  const d = l[0], c = pens(d), plan = text(d, 'Proof'), s = some(d.steps); bare = !d.docs;
  return `<section class="claim2">${says(d, c, link, l.slice(1).map(x => `, and the same${chipOf(x)}: ${link(x)}`).join(''))}${conds(d, c)}
<p><b>Why it holds.</b> ${plan ? txt(cap(plan), c) : ''}</p>${plan ? '' : of(d, 'Proof', '').map(gap).join('')}${s.length == 1 && !plan ? goes(s[0], c) : ''}${s.length > 1 ? steps(d, c, s, entries(d, 'Proof')) : ''}${ends(d, c)}${made}${refuses(d, c)}</section>`;
}
/** What the compiler proved by itself: the code does what the function says. */
function compiled(code) {
  const x = Object.values(code.chips)[0], c = colors(x.claim, x.math, pens(first).names);
  return `<div class="both"><div><h4>In Lean</h4><pre tabindex="0">${c.lean(x.claim)}</pre></div><div><h4>In math</h4>${x.math ? `<p class="m">${low(c.math(x.math))}</p>` : '<p class="note">This one has no short form in math yet. The Lean says it exactly.</p>'}</div></div>`;
}
/** Does everything on this note have its words? */
const state = (l, page) => l.some(d => some(d.problems).length) || page.includes('class="gap"') ? '<p class="state">Some explanations are still missing here. Each place says so.</p>' : '<p class="state full2">Every step here has its explanation, and the proof explorer has checked that each one is about the right step.</p>';
const examples = (d, c) => { const l = some(d.doc?.blocks).filter(b => !b.plain); return l.length ? `<h4>Examples that the build tries</h4>${l.map(b => `<pre tabindex="0">${c.lean(b.code)}</pre>`).join('')}` : '' };

/** The wide part of a note. `near` has the claims about it that a person wrote. */
export function wide(d, near, code, tools) {
  ({ esc, txt, colors, low, has } = tools); first = d; bare = !d.docs;
  const c = pens(d), lead = near.find(x => x.name == d.lead), onCode = code ? near.filter(x => x != lead && chipOf(x)) : [], rest = near.filter(x => x != lead && !onCode.includes(x)), same = Map.groupBy(onCode, x => last(x.name));
  const groups = [...same.values()], bytes = () => `<h5>What's proved about these bytes</h5><p>Calling the code always comes back with what the function answers${/: Returns /.test(flat(Object.values(code.chips)[0].claim)) ? '. It changes no memory but what came with the argument and its own part of the stack.' : ', or it says that there wasn\'t enough memory.'} <a href="#returns">What every claim promises</a> has a note of its own.</p>${groups.length ? groups.map((l, i) => coded(l, tools.source, i ? '' : `<details><summary>The part that the compiler proved by itself</summary>${compiled(code)}</details>`)).join('') : compiled(code)}`;
  const plan = lead && text(lead, 'Proof'), told = some(d.ways).length;
  if (d.kind == 'theorem') { const page = `${conds(d, c)}${some(d.steps).length ? `<section id="w-steps"><h4 class="told">Its proof, step by step</h4>${proof(d, c)}</section>` : ''}${refuses(d, c)}${examples(d, c)}`; return state([d], page) + page }
  const parts = [['w-steps', 'Step by step', told || lead ? `${lead ? `<p>First what the function has to do, and then each way that it can go, with the reason why it's right.</p><section class="claim2">${says(lead, pens(lead), tools.source)}${conds(lead, pens(lead))}</section>${plan ? `<p><b>How the proof goes.</b> ${txt(cap(plan), c)}</p>` : ''}` : `<p>These are all the ways that the function can go.${near.length || !code ? '' : ' Nobody has proved that they\'re the right ones, only that the machine code does the same.'}</p>`}${ways(d, lead)}${lead ? ends(lead, c) : ''}${examples(d, c)}` : ''],
    ['w-claims', lead || onCode.length ? 'What else is proved about it' : 'What\'s proved about it', rest.map(x => claim(x, tools.source)).join('') + (tools.rest ? `<h4>${rest.length ? 'More claims about it' : 'Claims about it'}</h4>${tools.rest}` : '')],
    ['w-code', 'Its machine code', code ? `<div class="codein"></div>${bytes()}` : ''],
    ['w-trust', 'What you still have to trust', tools.trusts]].filter(p => p[2]);
  return `${state([d, ...near], parts.map(p => p[2]).join(''))}<nav class="chips jump" aria-label="On this note">${parts.map(([id, t]) => `<button type="button" data-jump="${id}">${t}</button>`).join('')}</nav>
${parts.map(([id, t, h]) => `<section id="${id}"><h4 class="told" tabindex="-1">${t}</h4>${h}</section>`).join('')}`;
}
