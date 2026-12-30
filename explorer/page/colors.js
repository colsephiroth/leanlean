/* Colors for the code and the math in a note. Nothing gets added or left out: take the tags away, and it's the same text.
 *
 * `colors(code, math)` finds the names that stand in both. Each one gets a color of its own, so the reader can see which part of the math is which part of the Lean.
 * `like` is what an earlier call gave as `names`. Those names keep their colors, so the steps of a proof look like the note that they stand on.
 * Then `.lean(text)` and `.math(text)` give back HTML with these classes:
 *   hk a word of the language, ht a type, hn a number or a text in quotes, hc a comment, hd the name that gets defined, h1 to h6 a name in both, h0 one more of those, when the colors have run out
 * `brings(code, name)` is what the code says about one name. */
const { colors, esc } = (() => {
const esc = s => s.replace(/[&<>"']/g, c => `&#${c.charCodeAt()};`), span = (k, s) => k ? `<span class="h${k}">${esc(s)}</span>` : esc(s);

const WORDS = new Set(('def theorem lemma example abbrev instance class structure inductive mutual opaque axiom extends deriving where namespace section end open variable universe import export attribute macro syntax elab notation '
  + 'infix infixl infixr prefix postfix macro_rules elab_rules private protected public noncomputable unsafe partial nonrec local scoped termination_by decreasing_by if then else match with fun do let mut have show from for in while repeat '
  + 'return break continue unless try catch finally throw by at nomatch set_option λ ∀ ∃').split(' '));
const NAME = String.raw`(?:[\p{L}_][\p{L}\p{N}_'!?]*|«[^»]*»)`;
const TOKEN = new RegExp([String.raw`(--[^\n]*|/-[\s\S]*?-/)`, String.raw`("(?:\\[\s\S]|[^"\\])*"|'(?:\\[^']+|[^'\\])'|0[xb][\da-fA-F_]+|\d[\d_]*(?:\.\d+)?)`, String.raw`((?:[∀∃λ]|${NAME}(?:\.(?:${NAME}|\d+))*))`, String.raw`(\.(?:${NAME}|\d+)(?:\.(?:${NAME}|\d+))*)`, String.raw`(?:\s+|=>|:=|←|[^])`].join('|'), 'gu');
const KINDS = ['c', 'n', 'id', 'part'];
const read = code => { let line = false; return Array.from(code.matchAll(TOKEN), m => { const text = m[0], t = { kind: KINDS.find((_, i) => m[i + 1] != null), text, line }; if (text.trim()) line = false; else if (text.includes('\n')) line = true; return t; }); };
const simple = t => t?.kind == 'id' && !t.text.includes('.') && !WORDS.has(t.text) && t.text != '_';

/** The names that the code itself brings in: its arguments, its fields, and what comes after `fun`, `∀`, `let` or in a pattern. One letter by itself always counts, because Lean lets you leave out where it comes from. */
function brought(all) {
  const names = new Set(), l = all.filter(t => t.kind != 'c' && !/^\s+$/.test(t.text));
  l.forEach((t, i) => {
    if (t.kind == 'id' && /^\p{L}[₀-₉']*(\.|$)/u.test(t.text) && !WORDS.has(t.text)) names.add(t.text.split('.')[0]);
    const run = (j, end) => { const got = []; while (simple(l[j]) || l[j]?.text == '_') got.push(l[j++].text); if (end.includes(l[j]?.text)) got.forEach(n => names.add(n)); };
    if ('({⦃['.includes(t.text)) run(i + 1, [':']);
    else if (/^(fun|λ|∀|∃)$/.test(t.text)) run(i + 1, ['=>', ',', ':', '∈', '<', '≤']);
    else if (/^(let|for|mut)$/.test(t.text) && simple(l[i + 1])) names.add(l[i + 1].text);
    else if (l[i + 1]?.text == '←' && simple(t)) names.add(t.text);
    else if (t.text == '|') for (let j = i + 1; l[j] && !['=>', '|', ':='].includes(l[j].text); j++) { if (l[j].text == ':') break; if (simple(l[j]) && !/^\p{Lu}./u.test(l[j].text)) names.add(l[j].text); }
    else if (l[i + 1]?.text == ':' && simple(t) && t.line) names.add(t.text);
  });
  return names;
}

/* In the math: words, with their little numbers and letters above and below, code in backticks, and numbers. Most of it is English, so `that's` is one word. */
const MATH = /`[^`\n]+`|(?<w>[A-Za-zΑ-Ωα-ω][A-Za-zΑ-Ωα-ω0-9]*)(?<low>[₀-₉ᵢⱼₖₙᵣ₊₋]*)(?<up>[′']*)(?<tail>[a-z]*)|(?<n>\d+(?:,\d{3})*(?:\.\d+)?[⁰¹²³⁴-⁹]*)|[^]/gu;
const low = s => s.replace(/′/g, "'");
/* A name can also be an English word, like `first` or `is`. So a longer one only counts where the math goes on after it. */
const SHORT = /^(?!(is|or|as|at|of|to|in|on|by|no|we|it|an|if|be|do|so|up)$).{1,2}$/i, GOES_ON = /^([()\[\]},₀-₉ᵢⱼₖₙᵣ]|$|\n|\.(\s|$)|\s*[⇒=+·∈∉⊆×∘∪∩<>≤≥≠/|↦→⇀⇝^*∖∣−]|\s-\s\S)/;
/* `a` is a word too: "a word", but not "a is" or "a ∈". */
const article = (word, after) => /^[aA]$/.test(word) && /^ [a-z“`]/i.test(after) && !/^ (is|and|or|in|has|for|to|with|if|at|gives|isn't|then|the|on|by|from|as|when|of|holds|[a-z](?![a-z]))\b/i.test(after);

function colors(code, math, like) {
  const all = read(code || ''), names = math ? brought(all) : new Set(), first = all.findIndex(t => /^(def|theorem|lemma|abbrev|structure|inductive|class|instance|opaque)$/.test(t.text));
  const own = all.slice(first + 1).find(t => t.text.trim()), made = own?.kind == 'id' && first >= 0 ? own : null, last = made?.text.split('.').pop();
  /* which name a word of the math is, and how much of it */
  const which = (m, after) => {
    const { w, low: sub, up, tail } = m.groups;
    if (tail || article(w + sub, after) || !SHORT.test(w) && !sub && !up && !GOES_ON.test(after)) return null;
    for (const s of [w + sub + up, w + sub, w + up, w]) if (names.has(low(s))) return low(s);
    return w == last && /^[({\[]/.test(after) ? made : null;
  };
  const count = new Map();
  for (const m of (math || '').matchAll(MATH)) {
    if (m[0][0] == '`' && m[0].length > 1) { for (const t of read(m[0].slice(1, -1))) if (names.has(t.text.split('.')[0])) count.set(t.text.split('.')[0], (count.get(t.text.split('.')[0]) || 0) + 1); }
    else if (m.groups.w) { const n = which(m, math.slice(m.index + m[0].length)); if (n && n != made) count.set(n, (count.get(n) || 0) + 1); }
  }
  const color = new Map(like), free = [1, 2, 3, 4, 5, 6].filter(i => ![...color.values()].includes(i));
  const most = new Set([...count].filter(x => !color.has(x[0])).sort((a, b) => b[1] - a[1]).slice(0, free.length).map(x => x[0]));
  [...count.keys()].filter(n => most.has(n)).forEach((n, i) => color.set(n, free[i]));
  const pen = n => color.get(n) || (count.has(n) ? '0' : 0);

  const lean = (text, same = all) => (text == code ? same : read(text)).map((t, i, l) => {
    if (t.kind != 'id') return span(t.kind == 'c' || t.kind == 'n' ? t.kind : '', t.text);
    if (t == made) return span('d', t.text);
    if (WORDS.has(t.text) || l == all && (i == 0 || l[i - 1].text.endsWith('\n')) && /^[a-z]+_[a-z_]+$/.test(t.text)) return span('k', t.text);
    const [head] = t.text.split('.'), v = pen(head);
    if (v) return span(v, head) + esc(t.text.slice(head.length));
    return span(!names.has(head) && [head, t.text.split('.').pop()].every(s => /^\p{Lu}./u.test(s)) ? 't' : '', t.text);
  }).join('');
  return {
    names: color,
    lean,
    math: text => [...text.matchAll(MATH)].map(m => {
      const s = m[0], { w, n } = m.groups;
      if (s[0] == '`' && s.length > 1) return `<code>${lean(s.slice(1, -1))}</code>`;
      if (n) return span('n', s);
      if (!w) return esc(s);
      const name = which(m, text.slice(m.index + s.length));
      return span(name && name == made ? 'd' : pen(name), s);
    }).join(''),
  };
}

const between = n => String.raw`(?<![\p{L}\p{N}_'.])${n.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}(?![\p{L}\p{N}_'])`;
/** What the code itself says about one of its names: the line that brings it in, like `begins : own start ⊆ handed` for a field or `n : Nat` for an argument, and the comment above it. Or nothing. */
function brings(code, name) {
  const field = new RegExp(String.raw`(?:/--((?:(?!-/)[^])*)-/\s*)?\n([ ]+)(\|\s*)?(${between(name)}(?:[ ][^:\n]*)?:(?!=)[^\n]*(?:\n\2[ ]+[^\n]*)*)`, 'u').exec('\n' + (code || ''));
  if (field && (field[1] || !/[(){}⦃⦄]/.test(field[4].split(':')[0]))) return { line: field[4].replace(/\s*\/--[^]*$/, '').replace(/\s*\n\s*/g, ' ').trim(), says: field[1]?.replace(/\s+/g, ' ').trim() };
  for (const m of (code || '').matchAll(new RegExp(String.raw`[(\[{⦃]([^()\[\]{}⦃⦄:]*${between(name)}[^()\[\]{}⦃⦄:]*):(?!=)`, 'gu'))) {
    let depth = 1, i = m.index + m[0].length;
    for (; i < code.length && depth; i++) depth += '([{⦃'.includes(code[i]) ? 1 : ')]}⦄'.includes(code[i]) ? -1 : 0;
    return { line: `${name} : ${code.slice(m.index + m[0].length, i - 1).replace(/\s*:=[^]*$/, '').replace(/\s+/g, ' ').trim()}` };
  }
  return null;
}
return { colors, esc };
})();
