/* Drawings in the chat log. A drawing comes out of the chat as a piece of HTML or SVG that Claude wrote, and it should look here as it does there.
 *
 * Nothing in it can run, load or send anything:
 * - The browser reads the code in a document of its own, where scripts don't run and nothing loads.
 * - Then a new drawing gets built from the few elements and attributes on the lists below. Nothing else is carried over.
 * - If something in it isn't on the lists, like a script, a picture or a field to type in, there's no drawing at all, and the log shows its words.
 * - It goes into a shadow root, so its styles stay inside, and it can't reach out of its own box.
 *
 * `read(code)` gives back the drawing, or null. `put(host, drawing)` shows it. */
const HTML = new Set('div span p h1 h2 h3 h4 h5 h6 pre code b strong i em u s small sub sup br hr ul ol li dl dt dd table caption colgroup col thead tbody tfoot tr th td section article header footer figure figcaption blockquote mark kbd samp var time wbr style'.split(' '));
const SVG = new Set('svg g path rect circle ellipse line polyline polygon text tspan title desc defs marker linearGradient radialGradient stop clipPath mask pattern'.split(' '));
const KEPT = new Set(('class id style role lang dir colspan rowspan scope span start viewBox preserveAspectRatio width height x y x1 y1 x2 y2 dx dy cx cy r rx ry fx fy d points transform rotate pathLength textLength lengthAdjust offset '
  + 'gradientUnits gradientTransform spreadMethod clipPathUnits maskUnits maskContentUnits patternUnits patternContentUnits patternTransform refX refY markerWidth markerHeight markerUnits orient '
  + 'fill fill-opacity fill-rule clip-path clip-rule mask color opacity stroke stroke-width stroke-opacity stroke-dasharray stroke-dashoffset stroke-linecap stroke-linejoin stroke-miterlimit marker-start marker-mid marker-end '
  + 'stop-color stop-opacity vector-effect paint-order text-anchor dominant-baseline alignment-baseline baseline-shift font-family font-size font-style font-weight letter-spacing word-spacing visibility').split(' '));
const NS = 'http://www.w3.org/2000/svg', MOST = 100000;
/* In a style, the only address that counts is a part of the same drawing, like url(#arrow). A backslash could hide one, so there are none. */
const loads = s => /\\|@import|@namespace|@font-face|:host|::slotted|\b(url|src|image|image-set|cross-fade|element|attr|expression)\s*\(|position\s*:\s*(fixed|sticky)/i.test(s.replace(/url\(\s*(["']?)#[\w-]+\1\s*\)/g, ' '));

function copy(from, to) {
  for (const n of from.childNodes) {
    if (n.nodeType == 3) { to.append(document.createTextNode(n.data)); continue }
    if (n.nodeType == 8) continue;
    if (n.nodeType != 1) throw 'a part of an unknown kind';
    const svg = n.namespaceURI == NS, name = n.localName;
    if (name == 'a' && !svg) { copy(n, to); continue }                      // the words of a link, without the link
    if (!(svg ? SVG : HTML).has(name)) throw 'a <' + name + '>';
    const e = svg ? document.createElementNS(NS, name) : document.createElement(name);
    for (const { name: k, value } of n.attributes) {
      if (!KEPT.has(k) && !/^aria-[a-z]+$/.test(k)) continue;               // that includes everything that starts with "on"
      if (loads(value)) throw 'an address in ' + k;
      e.setAttribute(k, value);
    }
    if (name == 'style') { if (loads(n.textContent)) throw 'an address in a style'; e.textContent = n.textContent }
    else copy(n, e);
    to.append(e);
  }
}
const make = (name, kept, ...inside) => { const e = document.createElementNS(NS, name); for (const k in kept) e.setAttribute(k, kept[k]); e.append(...inside); return e };

export function read(code) {
  try {
    if (typeof code != 'string' || !code.trim() || code.length > MOST) throw 'nothing, or too much';
    const all = document.createDocumentFragment();
    copy(new DOMParser().parseFromString('<!DOCTYPE html><body>' + code, 'text/html').body, all);
    /* The chat has an arrowhead that every drawing can use. */
    for (const s of all.querySelectorAll('svg')) if (!s.parentElement?.closest('svg') && !all.querySelector('#arrow'))
      s.append(make('defs', {}, make('marker', { id: 'arrow', viewBox: '0 0 10 10', refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: 'auto-start-reverse' }, make('path', { class: 'tip', d: 'M2 1L8 5L2 9' }))));
    return all;
  } catch (e) { console.warn('A drawing is shown as words, because it has', e); return null }
}

/* What a drawing in the chat can count on: its colors, letters and classes. The dark colors are the chat's own, and so are the nine kinds of boxes. The page's color and the letters for code and math are the site's. */
const RAMPS = { purple: 'EEEDFE CECBF6 AFA9EC 534AB7 3C3489', teal: 'E1F5EE 9FE1CB 5DCAA5 0F6E56 085041', coral: 'FAECE7 F5C4B3 F0997B 993C1D 712B13', pink: 'FBEAF0 F4C0D1 ED93B1 993556 72243E', gray: 'EFEFEF D1D1D1 B3B3B3 5E5E5E 444444',
  blue: 'E6F1FB B5D4F4 85B7EB 185FA5 0C447C', green: 'EAF3DE C0DD97 97C459 3B6D11 27500A', amber: 'FAEEDA FAC775 EF9F27 854F0B 633806', red: 'FCEBEB F7C1C1 F09595 A32D2D 791F1F' };
const SHAPES = ['rect', 'circle', 'ellipse', 'polygon'];
const ramp = ([name, l]) => { const [a, b, c, d, e] = l.split(' ').map(x => '#' + x), k = '.c-' + name;
  return `${SHAPES.map(s => `${k}>${s},${s}${k}`)}{fill:light-dark(${a},${e});stroke:light-dark(${d},${c})}${k}>.t,${k}>.th{fill:light-dark(${e},${b})}${k}>.ts{fill:light-dark(${d},${c})}` };
export const LOOK = `:host{
--surface-0:light-dark(#eceff1,#1a2022);--surface-1:var(--bg);--surface-2:var(--paper);--bg-neutral:light-dark(#0000000d,#ffffff12);
--text-primary:light-dark(#1a1a1a,#efefef);--text-secondary:light-dark(#5e5e5e,#a8a8a8);--text-muted:light-dark(#6e6e6e,#9c9c9c);
--text-tint-violet:light-dark(#534ab7,#a69bea);--text-tint-blue:light-dark(#185fa5,#79a9eb);--text-tint-orange:light-dark(#a34a17,#e38f63);--text-tint-aqua:light-dark(#0f6e56,#61c3a6);
--text-accent:var(--text-tint-blue);--text-success:light-dark(#3b6d11,#97c459);--text-warning:light-dark(#854f0b,#ef9f27);--text-danger:light-dark(#a32d2d,#f09595);
--bg-accent:light-dark(#e6f1fb,#0c447c);--bg-success:light-dark(#eaf3de,#27500a);--bg-warning:light-dark(#faeeda,#633806);--bg-danger:light-dark(#fcebeb,#791f1f);
--border:light-dark(#0000001f,#ffffff24);--border-strong:light-dark(#0003,#ffffff3d);--border-stronger:light-dark(#0000004d,#ffffff57);
--border-accent:light-dark(#378add,#85b7eb);--border-success:light-dark(#639922,#97c459);--border-warning:light-dark(#ba7517,#ef9f27);--border-danger:light-dark(#e24b4a,#f09595);
--font-sans:system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif;--font-voice:var(--math);--font-mono:var(--mono);
--radius:8px;--pad-sm:8px;--pad-md:12px;--pad-lg:16px;--pad-xl:24px;--gap-xs:4px;--gap-sm:8px;--gap-md:12px;--gap-lg:16px;--gap-xl:24px;
--p:var(--text-primary);--s:var(--text-secondary);--t:var(--text-muted);--bg2:var(--surface-1);--b:var(--border);
color:var(--text-primary);font:400 16px/1.7 var(--font-sans);font-variant-ligatures:none;text-align:start}
*{box-sizing:border-box}
h1,h2,h3,h4,h5,h6{color:var(--text-primary);font-weight:500;line-height:1.4;margin:0 0 8px}h1{font-size:22px}h2{font-size:18px}h3,h4,h5,h6{font-size:16px}
p{margin:0 0 12px}b,strong,th{font-weight:500}code,pre,kbd,samp{font-family:var(--font-mono)}pre{tab-size:2}
svg{display:block;max-width:100%}
.sr-only{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%);white-space:nowrap;margin:0}
.t,.th{font-size:14px}.ts{font-size:12px}.th{font-weight:500}
text{font-family:var(--font-sans);fill:var(--text-primary)}text.ts{fill:var(--text-secondary)}
.box{fill:var(--surface-1);stroke:var(--border-strong)}
.arr{fill:none;stroke:light-dark(#73726c,#9c9a92);stroke-width:1.5}.leader{fill:none;stroke:var(--text-muted);stroke-width:.5;stroke-dasharray:3 3}
.tip{fill:none;stroke:light-dark(#73726c,#9c9a92);stroke:context-stroke;stroke-width:1.5;stroke-linecap:round;stroke-linejoin:round}
${Object.entries(RAMPS).map(ramp).join('\n')}`;

export function put(host, drawing) {
  const root = host.shadowRoot || host.attachShadow({ mode: 'open' }), look = document.createElement('style');
  look.textContent = LOOK;
  root.replaceChildren(look, drawing.cloneNode(true));
}
