/* The page "Since the first day": a note for each piece that got built, on the day when it went into main, and above them how much of Lean compiled.
 *
 * since.json has the pieces and the counts, and make.py puts in what's still on the board. `open(section, tools)` fills the page once. The tools are the page's own: the pen, the escaping and the colors.
 * Time runs along the days in New York. Each day is as wide as the others, so the curve and the notes under it belong together. */
const DAY = 864e5, T0 = Date.parse('2026-12-25T00:00-05:00'), NY = 'America/New_York';
const day = t => { const [y, m, d] = new Date(t).toLocaleDateString('en-CA', { timeZone: NY }).split('-'); return Math.round((Date.UTC(y, m - 1, d) - Date.UTC(2026, 11, 25)) / DAY) };
const say = t => new Date(t).toLocaleString('en-US', { timeZone: NY, month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' });
const date = d => new Date(Date.UTC(2026, 11, 25 + d, 12)).toLocaleDateString('en-US', { timeZone: 'UTC', month: 'short', day: 'numeric' });
const num = n => Math.round(n).toLocaleString('en-US'), near = n => num(Math.round(n / 50) * 50);

export function open(box, D, { esc, txt, ink, rng, stroke, square, shade, calm }) {
  const $ = c => box.querySelector('.' + c), f1 = n => Math.round(n * 10) / 10, small = () => innerWidth <= 820;
  const P = D.pieces.map((p, i) => ({ ...p, i, t: Date.parse(p.at) })), C = D.counts.map(c => ({ ...c, t: Date.parse(c.at) })), L = D.left;
  const first = P[0].t, last = Math.max(P.at(-1).t, C.at(-1).t), days = day(last) + 1, plan = P.filter(p => p.plan).length, found = P.length - plan;
  const X = t => (t - T0) / DAY / days;                                    // 0 to 1, over all the days
  /* What we measured are the points. Between two of them there's only a line, and before the first one it starts at 0. */
  const all = [{ t: first, n: 0 }, ...C];
  const value = t => { const k = all.findLastIndex(c => c.t <= t), a = all[k], b = all[k + 1]; return !a ? 0 : b ? a.n + (b.n - a.n) * (t - a.t) / (b.t - a.t) : a.n };
  let now = last, held = -1, run = 0;

  $('lead').textContent = `We've built ${P.length} pieces so far, and ${found} of them weren't in the plan. ${L.length} more are left before Lean itself compiles, as far as we know. New ones have kept turning up, so that number will most likely grow.`;
  $('days').innerHTML = Array.from({ length: days }, (_, d) => `<section class="date3" data-d="${d}"><h3>${date(d)}</h3><ul>${P.filter(p => day(p.t) == d).map(p => `<li><button type="button" class="bit3" data-i="${p.i}" data-sk="n-${p.plan ? 'plan' : 'found'}" aria-pressed="false">${esc(p.name)}${p.plan ? '' : '<small>not planned</small>'}</button></li>`).join('')}</ul></section>`).join('');
  $('key3').innerHTML = `<span><i style="background:var(--n-plan)"></i>${plan} were in the plan of December 26</span><span><i style="background:var(--n-found)"></i>${found} turned up on the way</span>`;
  $('rest').innerHTML = `<h2>Still to build</h2><p>The ${L.length} notes on <a href="#road">the board</a> that lead to Lean itself.</p>` + D.stops.map(s => { const l = L.filter(p => p.stop == s.id); return l.length ? `<h3>${esc(s.name)}: ${l.length}</h3><ul>${l.map(p => `<li class="${p.state}">${esc(p.name)}</li>`).join('')}</ul>` : '' }).join('')
    + '<p class="legend"><span><i style="background:var(--sticky)"></i>started</span><span><i style="background:var(--n-ready)"></i>can start</span><span><i style="background:var(--n-waits)"></i>waits</span></p>';
  const link = c => `<a href="https://github.com/colsephiroth/leanlean/commit/${c}"><code>${c}</code></a>`;
  $('told3').innerHTML = `<p><b>What's a piece:</b> something new that the compiler can do, or that it can't do without, on the way to Lean itself. We picked and named them from the history, so somebody else could come to a slightly different number. Mistakes that we fixed aren't counted, and neither is what Lean itself doesn't need: Arm, WebAssembly, the use-it-once check, the count of what code costs, the lints, the site and the log.</p>
<p><b>In the plan:</b> it was a step in the README's order of work by the end of December 26. That's when we settled how Lean's own values would come in.</p>
<p><b>The curve:</b> we took the compiler as it was at ${C.length} moments, and gave each one the same ${C[0].random[1] + C[0].easier[1]} functions of Lean. Each of them had 15 seconds. The numbers for all ${num(D.functions)} functions are worked out from that. The lines between the points are only drawn, and so is the start at 0.</p>
<div class="wide"><table><tr><th>Moment</th><th>Random ones that compile</th><th>Easier ones</th><th>Of all of Lean, about</th><th>Between</th></tr>${C.map(c => `<tr><td>${say(c.t)}, ${link(c.commit)}</td><td>${c.random.join(' of ')}</td><td>${c.easier.join(' of ')}</td><td>${near(c.n)}</td><td>${near(c.low)} and ${near(c.high)}</td></tr>`).join('')}</table></div>
<p>95 in 100 such ranges hold the true number. For the older versions, the tool that counts had to be fitted to them, so a few functions may have stopped at the tool and not at the compiler. And three that count on December 27 shouldn't have compiled: the code didn't know yet how Lean keeps its own expressions in memory. The next day, <a href="https://github.com/colsephiroth/leanlean/pull/139">#139 (types whose constructors never run)</a> made the compiler refuse them.</p><p>All times are New York's.</p>`;
  $('roll2').style.setProperty('--days', days);
  ink(box);

  const bar = (id, part) => `<svg viewBox="0 0 400 22" preserveAspectRatio="none" aria-hidden="true"><path d="${part > 0 ? shade(400, 20, rng(id), 9, Math.max(part, .012)) : ''}" style="stroke:var(--green);stroke-width:5;opacity:.75"/><path d="${square(400, 20, rng(id + 1))}" style="stroke:var(--ink);stroke-width:2.2"/></svg>`;
  function curve() {
    const e = $('curve'), w = e.clientWidth, h = e.clientHeight; if (!w) return;
    const l = 44, b = h - (small() ? 20 : 1), top = 26, most = Math.ceil(Math.max(...C.map(c => c.high)) / 1000) * 1000, by = most > 8000 ? Math.ceil(most / 6000) * 1000 : 1000;
    const x = t => l + X(t) * (w - l), y = n => b - n / most * (b - top); let s = '';
    for (let n = by; n <= most; n += by) s += `<path d="${stroke(l, y(n), w, y(n), rng(n), 1)}" style="stroke:var(--line);stroke-width:1.2;opacity:.35"/><text x="${l - 7}" y="${f1(y(n) + 4)}" text-anchor="end">${num(n)}</text>`;
    if (small()) for (let d = 0, by = Math.ceil(days / 7); d < days; d += by) s += `<text x="${f1(x(T0 + (d + .5) * DAY))}" y="${h - 2}" text-anchor="middle">${d ? date(d).split(' ')[1] : date(0)}</text>`;
    const seen = C.filter(c => c.t <= now), pts = all.filter(c => c.t <= now).map(c => [x(c.t), y(c.n)]); if (now < C.at(-1).t) pts.push([x(now), y(value(now))]);
    if (pts.length > 1) s += `<path d="M${pts.map(p => p.map(f1).join(' ')).join('L')}L${f1(pts.at(-1)[0])} ${b}L${f1(pts[0][0])} ${b}Z" style="fill:var(--green);opacity:.1"/><path d="${pts.slice(1).map((p, i) => stroke(...pts[i], ...p, rng('c' + i), 2.2)).join('')}" style="stroke:var(--green);stroke-width:4.5"/>`;
    for (const c of seen) s += `<path d="M${f1(x(c.t))} ${f1(y(c.high))}V${f1(y(c.low))}" style="stroke:var(--green);stroke-width:2;opacity:.55"/><circle cx="${f1(x(c.t))}" cy="${f1(y(c.n))}" r="5" style="fill:var(--green)"><title>${say(c.t)}: about ${near(c.n)}</title></circle>`;
    /* The newest number first, and an older one only where there's room for it. */
    const put = []; for (const c of [...seen].reverse()) {
      const end = x(now) - x(c.t) < 26 || put.some(p => p.x - x(c.t) < 40 && p.x > x(c.t)), r = x(c.t) + (end ? now == last && c == seen.at(-1) ? -9 : 4 : 22), yy = y(c.high) - 8;
      if (put.some(p => r > p.r - 48 && Math.abs(p.yy - yy) < 22)) continue;
      put.push({ x: x(c.t), r, yy }); s += `<text class="v" x="${f1(end ? r : x(c.t))}" y="${f1(yy)}" text-anchor="${end ? 'end' : 'middle'}">${near(c.n)}</text>`
    }
    s += `<path d="M${f1(x(now))} ${top - 6}V${b}" style="stroke:var(--red);stroke-width:2.4;stroke-dasharray:7 7"/>`;
    e.innerHTML = `<svg role="img" aria-label="About how many of Lean's functions compiled, over time. The numbers are in the table at the end of the page."><text class="k" x="${l + 8}" y="18">Functions of Lean that compile</text>${s}</svg>`
  }
  function show(t) {
    now = t; const n = P.filter(p => p.t <= t).length, v = value(t), when = t >= last ? 'Now' : say(t);
    $('at3').value = Math.round((t - T0) / 1e5); $('at3').setAttribute('aria-valuetext', when); $('when').textContent = when;
    $('bars').innerHTML = `<div><p><b>${n}</b> of ${P.length + L.length} pieces that we know of today</p>${bar('a', n / (P.length + L.length))}</div><div><p>About <b>${near(v)}</b> of Lean's ${num(D.functions)} functions compile</p>${bar('b', v / D.functions)}</div>`;
    for (const b of box.querySelectorAll('.bit3')) b.classList.toggle('later', P[b.dataset.i].t > t);
    for (const s of box.querySelectorAll('.date3')) s.classList.toggle('come', P.some(p => p.t <= t && day(p.t) == s.dataset.d));
    curve();
    /* With more days than fit, the moment stays in view. */
    const r = $('roll2'); r.scrollLeft = 44 + X(t) * (r.scrollWidth - 44) - r.clientWidth * .75
  }
  function tell(i, go) {
    held = i; const p = P[i], b = $('picked'); for (const n of box.querySelectorAll('.bit3')) n.setAttribute('aria-pressed', n.dataset.i == i);
    b.hidden = !p; if (!p) return;
    b.innerHTML = `<button type="button" class="shut" aria-label="Close">×</button><h2>${esc(p.name)}</h2><p class="st">${say(p.t)}. ${p.plan ? (/^Step/.test(p.plan) ? 'In the plan: ' + p.plan.toLowerCase() : esc(p.plan)) + '.' : "It wasn't in the plan."}</p><p>${txt(p.what)}</p><p>${[...(p.prs || []).map(x => `<a href="https://github.com/colsephiroth/leanlean/pull/${x.n}">#${x.n} (${esc(x.name)})</a>`), ...(p.commits || []).map(c => `<a href="https://github.com/colsephiroth/leanlean/commit/${c}">See the change</a>`)].join(', ')}</p>`;
    if (go && !small() && b.getBoundingClientRect().bottom > innerHeight) b.scrollIntoView({ block: 'nearest', behavior: calm ? 'auto' : 'smooth' })
  }
  const close = () => { const k = held; tell(-1); box.querySelector(`.bit3[data-i="${k}"]`)?.focus() };
  $('days').addEventListener('click', e => { const b = e.target.closest('.bit3'); if (b) tell(b.dataset.i == held ? -1 : +b.dataset.i, 1) });
  $('picked').addEventListener('click', e => { if (e.target.closest('.shut')) close() });
  box.addEventListener('keydown', e => { if (e.key == 'Escape' && held >= 0) close() });

  const stop = () => { cancelAnimationFrame(run); run = 0; $('play3').textContent = 'Play' };
  $('play3').onclick = () => {
    if (run) return stop();
    tell(-1); const from = now >= last ? first : now, long = Math.min(30, 3 * days) * 1000; let t1 = null; $('play3').textContent = 'Stop';
    const step = t => { if (!box.offsetWidth) return stop(); t1 ??= t; const x = from + (t - t1) / long * (last - first); if (x >= last) { show(last); return stop() } show(x); run = requestAnimationFrame(step) };
    run = requestAnimationFrame(step)
  };
  $('at3').max = Math.round(days * DAY / 1e5);
  $('at3').oninput = () => { stop(); show(Math.min(last, Math.max(first, T0 + $('at3').value * 1e5))) };
  show(last); new ResizeObserver(curve).observe($('curve')); document.fonts?.ready.then(curve)
}
