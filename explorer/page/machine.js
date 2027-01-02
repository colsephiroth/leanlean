/* The machine code of a function, on its page in the proof explorer. This runs before the explorer's own script, which says what `explorer.addOn` can have and where that goes. What `$`, `esc`, `words` and `pensOf` do stands there too. */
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
const num = s => s == null ? 'not said' : s == '0' ? 'none' : /^\d+$/.test(s) ? plural(+s, 'byte') : `<span class="lean">${esc(s)}</span>`;
const stats = d => {
  const m = list_(d.machine); if (!m.length) return ''; const line = (what, f) => `<tr><th>${what}</th>${m.map(x => `<td>${f(x)}</td>`).join('')}</tr>`;
  return `<table class="stats"><thead><tr><th></th>${m.map(x => `<th>${x.chip}</th>`).join('')}</tr></thead><tbody>${line('Machine code', x => num(x.cost?.bytes))}${line('Instructions', x => list_(x.programs).reduce((a, p) => a + p.lines.length, 0))}${line('Stack, at most', x => num(x.cost?.stack))}${line('New memory, at most', x => num(x.cost?.room))}${line('Conditions', x => list_(x.conds).length || 'none')}${line('C that it trusts', x => /trusts this code/.test(x.trusts) ? words(x.trusts.split('proof: ')[1]?.split('\n')[0] || 'some') : 'none')}${line('Rests on', x => axioms(x.axioms))}</tbody></table>`;
};

/* ---- where it goes */
let shown = null;
document.getElementById('main').addEventListener('click', e => { const b = e.target.closest('[data-chip]'); if (b) { chip = b.dataset.chip; $('machine').innerHTML = machine(shown); lights(); $('machine').querySelector(`[data-chip="${chip}"]`).focus() } });
document.getElementById('main').addEventListener('change', e => { if (e.target.id == 'hex') { hex = e.target.checked; $('machine').innerHTML = machine(shown); lights(); $('hex').focus() } });
explorer.addOn = {
  stats,
  more: d => list_(d.machine).length ? `<h2>The machine code</h2><div id="machine">${machine(d)}</div>` : '',
  ready(d) { shown = d; lights() },
  proved: d => list_(d.machine).length || list_(d.claims).length ? 'Only what the compiler proved about its code, below. Nobody has proved that the function itself is the right one.' : '',
  beside: a => /\bArm\b/.test(a.name) ? ' on Arm' : /\bX86\b/.test(a.name) ? ' on x86-64' : '',
  why: 'Why its machine code is right',
  count: () => `<li>${plural(LIST.filter(x => list_(x.chips).length).length, 'function')} with proved machine code</li>`,
  made: ', like the proof that <span class="lean">compile_def</span> makes. Those stand on the page of their function',
  rests: 'our description of a chip',
  plain: /^\w*Word$/,
};
