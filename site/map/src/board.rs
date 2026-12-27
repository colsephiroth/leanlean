//! Puts a part of the board into lists for the graphics chip: links, marks, boxes and letters.

use crate::graph::{Graph, Shown, DOWN, UP};
use crate::layout::{Box, Layout, MANY};
use crate::pen::{mix, Color, Dice, Pen, Seg, P};
use crate::text::{Letter, Type, CODE, HEAD, LINE, NAME, NOTE, NUMBER, SIZE, SMALL};
use std::collections::BTreeMap;

/// The colors, in the order that map.js sends them.
#[derive(Clone, Copy, Default)]
pub struct Inks {
    pub bg: Color,
    pub ink: Color,
    pub soft: Color,
    pub line: Color,
    pub blue: Color,
    pub green: Color,
    pub red: Color,
    pub orange: Color,
    pub sticky: Color,
    /// What's written on a sticky note.
    pub note: Color,
}
pub const INKS: usize = 10;

impl Inks {
    pub fn new(c: [Color; INKS]) -> Inks {
        let [bg, ink, soft, line, blue, green, red, orange, sticky, note] = c;
        Inks { bg, ink, soft, line, blue, green, red, orange, sticky, note }
    }
}

// What each kind of node looks like, by its number in map.js.
const GROUP: u8 = 0;
const BUILT: u8 = 1;
const PROGRESS: u8 = 2;
const SCOPE: u8 = 3;
const IDEA: u8 = 4;
const OUT: u8 = 5;
const THEOREM: u8 = 7;
const LIBRARY: u8 = 8;
const LIBRARY_THEOREM: u8 = 9;
const AXIOM: u8 = 10;

/// What's written on a node, and where.
#[derive(Default, Clone)]
pub struct Label {
    lines: Vec<(u8, String, f32, f32)>,
    pub h: f32,
    /// How much of the box the numbers take: what it's made of (on the right), and what leads to it (on the left).
    pub cut: [f32; 2],
    number: [String; 2],
}

impl Label {
    pub fn is_for(&self, numbers: &[String; 2]) -> bool {
        self.h > 0. && self.number == *numbers
    }

    /// Get its letters onto the sheet.
    pub fn ready(&self, t: &mut Type) {
        for (font, text, ..) in &self.lines {
            t.ready(*font, text);
        }
    }
}

/// Two numbers for each direction: how wide a number's part is at least.
pub fn label(t: &mut Type, g: &Graph, k: usize, w: f32, touch: bool, numbers: [String; 2]) -> Label {
    let x = &g.nodes[k];
    let mut cut = [0.; 2];
    for dir in [DOWN, UP] {
        if !numbers[dir].is_empty() {
            let least = match (dir, touch) {
                (DOWN, true) => 44.,
                (DOWN, _) => 34.,
                (_, true) => 34.,
                _ => 26.,
            };
            cut[dir] = (t.long(NUMBER, &numbers[dir]) + 11.).max(least);
        }
    }
    let from = if cut[UP] > 0. { cut[UP] + 8. } else { 13. };
    let room = w - from - cut[DOWN] - 6.;
    let font = if !x.idea { CODE } else if x.look == GROUP { HEAD } else { NAME };
    let mut lines: Vec<(u8, String)> = t.wrap(font, &x.name, room).into_iter().map(|l| (font, l)).collect();
    if !x.small.is_empty() {
        lines.extend(t.wrap(SMALL, &x.small, room).into_iter().map(|l| (SMALL, l)));
    }
    let high: f32 = lines.iter().map(|l| LINE[l.0 as usize]).sum();
    let h = (high + 14.).max(46.);
    let mut y = (h - high) / 2.;
    let lines = lines
        .into_iter()
        .map(|(font, text)| {
            let f = font as usize;
            let base = y + LINE[f] / 2. + SIZE[f] * 0.34;
            y += LINE[f];
            (font, text, from, base)
        })
        .collect();
    Label { lines, h, cut, number: numbers }
}

/// How much there is to see at a zoom. Between two changes of it, zooming needs no new lists.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Level {
    /// 0 is spots of color, 1 is plain boxes, 2 is everything.
    pub detail: u8,
    /// The fonts that are large enough to read, one bit each. The others are scribbles.
    reads: u8,
}

impl Level {
    /// `zoom` is in the page's pixels for each unit, and `pixels` in real ones.
    pub fn at(zoom: f32, pixels: f32) -> Level {
        let detail = if zoom >= 0.42 { 2 } else if zoom >= 0.15 { 1 } else { 0 };
        if detail == 0 {
            return Level::far();
        }
        let reads = (0..SIZE.len()).filter(|&i| SIZE[i] * pixels >= 5.).map(|i| 1 << i).sum();
        Level { detail, reads }
    }

    /// All of the board, as spots of color. Nothing's written on it but the note.
    pub fn far() -> Level {
        Level { detail: 0, reads: 1 << NOTE }
    }

    /// The nearest levels: what you get if you zoom out a lot, and if you zoom in.
    pub fn next(self, ratio: f32) -> (Level, Option<Level>) {
        match self.detail {
            2 => (Level::at(0.4, 0.4 * ratio), None),
            1 => (Level::far(), Some(Level::at(0.42, 0.42 * ratio))),
            _ => (Level::far(), Some(Level::at(0.15, 0.15 * ratio))),
        }
    }

    fn reads(self, font: u8) -> bool {
        self.reads >> font & 1 == 1
    }

    /// How long the sides of a tile are, or nothing if all of the board is one.
    pub fn side(self) -> Option<f32> {
        [None, Some(3072.), Some(1024.)][self.detail as usize]
    }

    /// How far a curve may be off.
    fn off(self) -> f32 {
        [2., 0.3, 0.06][self.detail as usize]
    }
}

/// Everything that a drawing depends on.
pub struct Scene<'a> {
    pub g: &'a Graph,
    pub shown: &'a Shown,
    pub lay: &'a Layout,
    pub labels: &'a [Label],
    /// Where each node is right now, and how much of it has appeared.
    pub at: &'a dyn Fn(usize) -> (Box, f32),
    pub inks: Inks,
    /// What gets drawn. In a tile that's everything with its middle in here, so that nothing is in two of them. Otherwise it's all that reaches into it.
    pub region: Box,
    pub tile: bool,
    /// The point that all numbers count from, so that they stay small.
    pub origin: P,
    pub level: Level,
}

/// One box in the lists of a tile: where it is, and where its lines and its letters end. They start where those of the one before it end.
pub struct Part {
    pub b: Box,
    pub lines: usize,
    pub letters: usize,
}

/// A stem that a node's links share, and how far it goes.
struct Stem {
    x: f32,
    y: f32,
    far: f32,
    see: u8,
}
/// The node, where the stem is, whether it goes down, and whether it's dashed.
type Stems = BTreeMap<(usize, u32, bool, bool), Stem>;

/// How dark a faint link is. So many lie on top of each other that they have to be see-through: where it's dark, a lot goes through.
pub fn faint(zoom: f32, ratio: f32) -> f32 {
    [0.05, 0.032, 0.07][Level::at(zoom, zoom).detail as usize] * ratio.clamp(1., 2.5)
}

impl Scene<'_> {
    fn pen<'a>(&self, out: &'a mut Vec<Seg>, x: f32, y: f32, color: Color, width: f32) -> Pen<'a> {
        Pen { out, x: x - self.origin.0, y: y - self.origin.1, color, width, off: self.level.off(), tile: None }
    }

    fn mine(&self, b: &Box) -> bool {
        if self.tile { self.region.holds(b.x + b.w / 2., b.y + b.h / 2.) } else { b.grow(12., 12.).meets(&self.region) }
    }

    /// With thousands of links, only the ones that hold the board together are lines. The others are faint.
    pub fn links(&self, out: &mut Vec<Seg>) {
        let crowd = self.shown.keys.len() > MANY;
        let c = self.inks;
        let color = mix(c.line, c.bg, if crowd && self.level.detail == 0 { 0.6 } else { 1. });
        let which = self.shown.links.iter().copied().filter(|&e| {
            let l = &self.g.links[e];
            !crowd || self.lay.lead[l.to] == Some(l.from)
        });
        self.lines(out, which, color, 2.);
    }

    /// The faint links: only where each one starts and ends. From close up, only if one of its ends is there to see.
    pub fn faint(&self, out: &mut Vec<[f32; 4]>) {
        if self.shown.keys.len() <= MANY {
            return;
        }
        let (x, y) = self.origin;
        for &e in &self.shown.links {
            let l = &self.g.links[e];
            let (p, q) = (self.lay.at[l.from], self.lay.at[l.to]);
            if self.lay.lead[l.to] != Some(l.from) && (self.level.detail == 0 || p.meets(&self.region) || q.meets(&self.region)) {
                out.push([p.right() + 3. - x, p.y + 23. - y, q.x - 3. - x, q.y + 23. - y]);
            }
        }
    }

    /// One node's links, in a color of their own.
    pub fn marks(&self, out: &mut Vec<Seg>, k: usize, color: Color, width: f32) {
        let which = self.shown.links.iter().copied().filter(|&e| self.g.links[e].from == k || self.g.links[e].to == k);
        self.lines(out, which, color, width);
    }

    fn lines(&self, out: &mut Vec<Seg>, which: impl Iterator<Item = usize>, color: Color, width: f32) {
        let (mut heads, mut stems) = (vec![false; self.g.nodes.len()], Stems::new());
        for e in which {
            self.link(out, e, color, width, &mut heads, &mut stems);
        }
        for ((k, x, down, by_hand), stem) in stems {
            self.stem(out, k, f32::from_bits(x), down, by_hand, stem, color, width);
        }
    }

    pub fn ring(&self, out: &mut Vec<Seg>, k: usize, zoom: f32) {
        let (b, _) = (self.at)(k);
        let mut p = self.pen(out, b.x - 7., b.y - 7., self.inks.red, 3.4f32.max(2.4 / zoom));
        let line = p.pill(b.w + 14., b.h + 14., &mut Dice::new(k + 77));
        p.path(&line);
    }

    /// A stem sways a little, the same way each time.
    fn sway(m: f32, v: f32) -> f32 {
        m + (v * 0.031 + m).sin() * 1.8
    }

    fn line_pen<'a>(&self, out: &'a mut Vec<Seg>, color: Color, see: u8, width: f32) -> Pen<'a> {
        let color = [color[0], color[1], color[2], (color[3] as u32 * see as u32 / 255) as u8];
        Pen { tile: self.tile.then_some(self.region), ..self.pen(out, 0., 0., color, width) }
    }

    /// The part of a link that's its own. What it shares with others goes into `stems`.
    #[allow(clippy::too_many_arguments)]
    fn link(&self, out: &mut Vec<Seg>, e: usize, color: Color, width: f32, heads: &mut [bool], stems: &mut Stems) {
        let l = &self.g.links[e];
        let ((p, seen), (q, seen_too)) = ((self.at)(l.from), (self.at)(l.to));
        let outline = self.lay.outline;
        let (x, y, to_x, to_y);
        if outline {
            x = p.x + 9.;
            y = if q.y > p.y { p.bottom() + 2. } else { p.y };
            to_x = q.x - 1.;
            to_y = q.y + 23f32.min(q.h / 2.);
        } else {
            x = p.right() + 3.;
            y = p.y + 23.;
            to_x = q.x - 3.;
            to_y = q.y + 23.;
        }
        let (r, detail) = (self.region, self.level.detail);
        let see = (255. * seen.min(seen_too)) as u8;
        let down = to_y > y;
        // Where the stem is, and how round the corners are. A link that has none goes its own way.
        let mut same = Dice::new(l.from + 900);
        let m = if outline { x } else { to_x - (to_x - x) / 2. + same.off(3.) };
        let start = if outline { y } else { y + same.off(2.) };
        let bend = if outline || detail == 0 { 0. } else { 14f32.min((to_y - y).abs() / 2.) };
        let stem = outline || to_x - x <= 60. && (bend == 14. || detail == 0 && (to_y - y).abs() >= 2.);
        if stem {
            let s = stems.entry((l.from, m.to_bits(), down, l.by_hand)).or_insert(Stem { x, y: start, far: to_y, see: 0 });
            s.far = if down { s.far.max(to_y) } else { s.far.min(to_y) };
            s.see = s.see.max(see);
        }
        let (left, high) = (if stem { m } else { x }, if stem { to_y } else { y });
        if left.min(to_x) - 16. > r.right() || left.max(to_x) + 8. < r.x || high.min(to_y) - 16. > r.bottom() || high.max(to_y) + 16. < r.y {
            return;
        }
        let mut pen = self.line_pen(out, color, see, width);
        let mut to: Vec<P> = vec![];
        let by = if down { bend } else { -bend };
        if stem {
            to.push((if detail == 0 { m } else { Self::sway(m, to_y - by) }, to_y - by));
            if bend > 0. {
                to.extend([(m + bend * 0.3, to_y - by * 0.3), (m + bend, to_y)]);
            }
            to.push((to_x, to_y));
        } else if detail == 0 || bend < 1. {
            to.extend([(x, start), (to_x, to_y)]);
        } else if to_x - x > 60. {
            let mut dice = Dice::new(e + 5000);
            pen.curve((x, y), (x + 80., y + dice.off(7.)), (to_x - 80., to_y + dice.off(7.)), (to_x, to_y), &mut to);
        } else {
            to.extend([(x, start), (m - bend, y), (m - bend * 0.3, y + by * 0.3), (Self::sway(m, y + by), y + by)]);
            to.extend([(m + bend * 0.3, to_y - by * 0.3), (m + bend, to_y), (to_x, to_y)]);
        }
        if l.by_hand && detail == 2 {
            pen.dashes(&to, 7., 8.);
        } else {
            pen.path(&to);
        }
        if !outline && detail > 0 && !heads[l.to] {
            heads[l.to] = true;
            let mut dice = Dice::new(l.to);
            let mut end = |s: f32| (to_x - 9. + dice.off(1.), to_y + s * 6. + dice.off(1.));
            let (a, b) = (end(-1.), end(1.));
            pen.path(&[a, (to_x, to_y), b]);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn stem(&self, out: &mut Vec<Seg>, k: usize, m: f32, down: bool, by_hand: bool, s: Stem, color: Color, width: f32) {
        let (r, detail) = (self.region, self.level.detail);
        let outline = self.lay.outline;
        if s.x.min(m) - 16. > r.right() || s.x.max(m) + 16. < r.x || s.y.min(s.far) - 16. > r.bottom() || s.y.max(s.far) + 16. < r.y {
            return;
        }
        let mut pen = self.line_pen(out, color, s.see, width);
        if detail == 0 {
            pen.path(&[(s.x, s.y), (m, s.y), (m, s.far)]);
            return;
        }
        let by = if outline { 0. } else if down { 14. } else { -14. };
        let mut to: Vec<P> = vec![(s.x, s.y)];
        // The corner turns around the height of its node, and the pen starts a little off.
        let y = (self.at)(k).0.y + 23.;
        let from = if outline { s.y } else { y + by };
        if !outline {
            to.extend([(m - 14., y), (m - 14. * 0.3, y + by * 0.3), (Self::sway(m, from), from)]);
        }
        let end = s.far - by;
        let every = if detail == 2 { 26. } else { 400. };
        // Steps that are the same in all tiles. Dashes have to be counted from the start, and of a line it's enough to have what's here.
        let dashed = by_hand && detail == 2;
        let (mut low, mut high) = (from.min(end), from.max(end));
        if !dashed {
            (low, high) = (low.max(r.y - 2. * every), high.min(r.bottom() + 2. * every));
        }
        let steps = (low / every).ceil() as i32..=(high / every).floor() as i32;
        let mut stops: Vec<P> = steps.map(|i| i as f32 * every).filter(|&v| v > low + 1. && v < high - 1.).map(|v| (Self::sway(m, v), v)).collect();
        if !down {
            stops.reverse();
        }
        if dashed || (low, high) == (from.min(end), from.max(end)) {
            to.extend(stops);
            to.push((Self::sway(m, end), end));
        } else {
            // Not all of it: the start and the end only if they're near.
            let near = |v: f32| v >= low && v <= high;
            if !near(from) {
                pen.path(&to);
                to.clear();
            }
            to.extend(stops);
            if near(end) {
                to.push((Self::sway(m, end), end));
            }
        }
        if dashed {
            pen.dashes(&to, 7., 8.);
        } else {
            pen.path(&to);
        }
    }

    pub fn boxes(&self, out: &mut Vec<Seg>, letters: &mut Vec<Letter>, t: &mut Type) -> Vec<Part> {
        let mut parts = vec![];
        // The outline goes a little past the box.
        let mut part = |b: &Box, out: &Vec<Seg>, letters: &Vec<Letter>| parts.push(Part { b: b.grow(8., 8.), lines: out.len() / 4, letters: letters.len() / 4 });
        for &k in &self.shown.keys {
            let (b, seen) = (self.at)(k);
            if self.mine(&b) {
                self.node(out, letters, t, k, b, seen);
                part(&b, out, letters);
            }
        }
        let c = self.inks;
        for (b, m) in self.lay.more.iter().zip(&self.shown.more) {
            if !self.mine(b) {
                continue;
            }
            let mut p = self.pen(out, b.x, b.y, c.bg, 1.8);
            p.fill(0., 0., b.w, b.h);
            p.color = c.line;
            for side in p.square(b.w, b.h, &mut Dice::new(m.1)) {
                p.dashes(&side, 6., 6.);
            }
            let text = format!("{} more {}", m.2, if m.0 == DOWN { "under this" } else { "above this" });
            if self.level.reads(SMALL) {
                self.write(letters, t, SMALL, &text, b.x + 14., b.y + 28., c.ink);
            }
            part(b, out, letters);
        }
        parts
    }

    fn write(&self, letters: &mut Vec<Letter>, t: &mut Type, font: u8, text: &str, x: f32, y: f32, color: Color) {
        t.put(letters, font, text, x - self.origin.0, y - self.origin.1, color);
    }

    fn node(&self, out: &mut Vec<Seg>, letters: &mut Vec<Letter>, t: &mut Type, k: usize, b: Box, seen: f32) {
        let c = self.inks;
        let look = self.g.nodes[k].look;
        let tone = |x: Color, part: f32| mix(x, c.bg, part * seen);
        let Box { w, h, .. } = b;
        // The line, what's written, how wide the line is, and how much of the box is shaded.
        let (line, words, width, shade) = match look {
            GROUP => (c.ink, c.ink, 2.3, 0.),
            BUILT => (c.green, c.ink, 2.3, 1.),
            PROGRESS => (c.orange, c.ink, 2.3, 0.5),
            SCOPE => (c.blue, c.ink, 2.3, 0.),
            IDEA => (c.sticky, c.note, 0., 0.),
            OUT => (c.line, c.soft, 2.3, 0.),
            LIBRARY | LIBRARY_THEOREM => (c.line, c.soft, 1.6, 0.),
            AXIOM => (c.ink, c.bg, 1.7, 0.),
            _ => (c.ink, c.ink, 1.7, 0.),
        };
        let round = matches!(look, THEOREM | LIBRARY_THEOREM);
        let detail = self.level.detail;
        let mut p = self.pen(out, b.x, b.y, c.bg, width);

        if detail == 0 {
            let part = match look {
                GROUP | IDEA | AXIOM => 1.,
                BUILT | PROGRESS | SCOPE => 0.7,
                THEOREM => 0.5,
                LIBRARY | LIBRARY_THEOREM => 0.3,
                _ => 0.36,
            };
            p.color = tone(line, part);
            p.fill(0., 0., w, h);
            return;
        }

        let mut dice = Dice::new(k);
        if look == IDEA {
            // A sticky note: a shadow where its lower edge comes off the board, and no outline.
            p.color = tone(mix(c.note, c.bg, 0.16), 1.);
            p.width = 5.;
            p.path(&[(5., h + 0.5), (w * 0.35, h), (w * 0.7, h + 1.), (w - 4., h + 2.5)]);
            p.color = tone(c.sticky, 1.);
            p.fill(0., 0., w, h);
        } else {
            p.color = if look == AXIOM { tone(c.ink, 1.) } else { c.bg };
            if round { p.fill_round(w, h) } else { p.fill(0.5, 0.5, w - 1., h - 1.) }
            if shade > 0. {
                p.color = tone(line, 0.27);
                p.width = 4.5;
                if detail == 2 {
                    p.shade(w, h, &mut dice, 9., shade);
                } else {
                    p.color = tone(line, 0.15);
                    p.fill(1., 1., w * shade - 2., h - 2.);
                }
            }
            p.color = tone(line, 1.);
            p.width = width;
            if detail == 1 {
                if round {
                    let s = p.pill(w, h, &mut dice);
                    p.path(&s);
                } else {
                    p.path(&[(0., 0.), (w, 0.), (w, h), (0., h), (0., 0.)]);
                }
            } else if round {
                let s = p.pill(w, h, &mut dice);
                p.path(&s);
            } else {
                for _ in 0..if look == GROUP { 2 } else { 1 } {
                    for side in p.square(w, h, &mut dice) {
                        if look == OUT { p.dashes(&side, 7., 8.) } else { p.path(&side) }
                    }
                }
            }
        }

        let l = &self.labels[k];
        p.width = 1.4;
        p.color = match look {
            IDEA => tone(mix(c.note, c.sticky, 0.5), 1.),
            AXIOM => tone(mix(c.bg, c.ink, 0.6), 1.),
            _ => tone(line, 0.6),
        };
        for (cut, x) in [(l.cut[UP], l.cut[UP]), (l.cut[DOWN], w - l.cut[DOWN])] {
            if cut > 0. {
                let s = p.stroke((x, 7.), (x, h - 7.), &mut dice, 1.2);
                p.path(&s);
            }
        }

        let paper = match look {
            IDEA => c.sticky,
            AXIOM => c.ink,
            _ => c.bg,
        };
        let words = mix(words, paper, seen);
        for (font, text, x, y) in &l.lines {
            let size = SIZE[*font as usize];
            if self.level.reads(*font) {
                self.write(letters, t, *font, text, b.x + x, b.y + y, words);
            } else {
                // Too small to read, so it's a scribble.
                p.color = mix(words, paper, 0.45);
                p.width = 3.;
                let long = (text.len() as f32 * size * 0.5).min(w - x - l.cut[DOWN] - 6.);
                let y = y - size * 0.3;
                p.line((*x, y), (x + long, y));
            }
        }
        if self.level.reads(NUMBER) {
            for (dir, left) in [(UP, 0.), (DOWN, w - l.cut[DOWN])] {
                if l.cut[dir] > 0. {
                    let long = t.long(NUMBER, &l.number[dir]);
                    let x = left + (l.cut[dir] - long) / 2.;
                    self.write(letters, t, NUMBER, &l.number[dir], b.x + x, b.y + h / 2. + 5., words);
                }
            }
        }
    }

    /// What somebody wrote on the board next to the start.
    pub fn note(&self, letters: &mut Vec<Letter>, t: &mut Type, lines: &[(String, f32, f32)]) {
        if self.level.reads(NOTE) {
            for (text, x, y) in lines.iter().filter(|l| !self.tile || self.region.holds(l.1 + 120., l.2)) {
                self.write(letters, t, NOTE, text, *x, *y, self.inks.blue);
            }
        }
    }
}
