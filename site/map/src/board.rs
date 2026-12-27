//! Puts the visible part of the board into lists for the graphics chip: links, marks, boxes and letters.

use crate::graph::{Graph, Shown, DOWN, UP};
use crate::layout::{Box, Layout, MANY};
use crate::pen::{mix, Color, Dice, Pen, Seg, P};
use crate::text::{Letter, Type, CODE, HEAD, LINE, NAME, NOTE, NUMBER, SIZE, SMALL};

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

/// Everything that a drawing depends on.
pub struct Scene<'a> {
    pub g: &'a Graph,
    pub shown: &'a Shown,
    pub lay: &'a Layout,
    pub labels: &'a [Label],
    /// Where each node is right now, and how much of it has appeared.
    pub at: &'a dyn Fn(usize) -> (Box, f32),
    pub inks: Inks,
    pub region: Box,
    /// The point that all numbers count from, so that they stay small.
    pub origin: P,
    /// Pixels on the screen for each unit, on the page and on the real screen.
    pub zoom: f32,
    pub pixels: f32,
}

/// How much there is to see at a zoom: 0 is spots of color, 1 is plain boxes, 2 is everything.
pub fn detail(zoom: f32) -> u8 {
    if zoom >= 0.42 { 2 } else if zoom >= 0.15 { 1 } else { 0 }
}

/// How dark a faint link is. So many lie on top of each other that they have to be see-through: where it's dark, a lot goes through.
pub fn faint(zoom: f32, ratio: f32) -> f32 {
    [0.05, 0.032, 0.07][detail(zoom) as usize] * ratio.clamp(1., 2.5)
}

/// Whether letters of this size can still be read.
pub fn readable(size: f32, pixels: f32) -> bool {
    size * pixels >= 5.
}

impl Scene<'_> {
    fn pen<'a>(&self, out: &'a mut Vec<Seg>, x: f32, y: f32, color: Color, width: f32) -> Pen<'a> {
        Pen { out, x: x - self.origin.0, y: y - self.origin.1, color, width, scale: self.pixels }
    }

    /// `faint` gets the links that are one of thousands: only where each one starts and ends.
    pub fn links(&self, out: &mut Vec<Seg>, faint: &mut Vec<[f32; 4]>) {
        let crowd = self.shown.keys.len() > MANY;
        let c = self.inks;
        let mut heads = vec![false; self.g.nodes.len()];
        // The links that hold the board together come last, on top of the others.
        for main in [false, true] {
            for &e in &self.shown.links {
                let l = &self.g.links[e];
                if (self.lay.lead[l.to] == Some(l.from)) != main {
                    continue;
                }
                if crowd && !main {
                    // From close up, only if one of its ends is there to see.
                    let (p, q) = (self.lay.at[l.from], self.lay.at[l.to]);
                    if detail(self.zoom) == 0 || p.meets(&self.region) || q.meets(&self.region) {
                        let (x, y) = self.origin;
                        faint.push([p.right() + 3. - x, p.y + 23. - y, q.x - 3. - x, q.y + 23. - y]);
                    }
                    continue;
                }
                let part = if crowd && detail(self.zoom) == 0 { 0.6 } else { 1. };
                self.link(out, e, mix(c.line, c.bg, part), 2., &mut heads);
            }
        }
    }

    /// One node's links, in a color of their own.
    pub fn marks(&self, out: &mut Vec<Seg>, k: usize, color: Color, width: f32) {
        let mut heads = vec![false; self.g.nodes.len()];
        for &e in &self.shown.links {
            if self.g.links[e].from == k || self.g.links[e].to == k {
                self.link(out, e, color, width, &mut heads);
            }
        }
    }

    pub fn ring(&self, out: &mut Vec<Seg>, k: usize) {
        let (b, _) = (self.at)(k);
        let mut p = self.pen(out, b.x - 7., b.y - 7., self.inks.red, 3.4f32.max(2.4 / self.zoom));
        let line = p.pill(b.w + 14., b.h + 14., &mut Dice::new(k + 77));
        p.path(&line);
    }

    fn link(&self, out: &mut Vec<Seg>, e: usize, color: Color, width: f32, heads: &mut [bool]) {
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
        let (r, detail) = (self.region, detail(self.zoom));
        if x.min(to_x) - 8. > r.right() || x.max(to_x) + 8. < r.x || y.min(to_y) - 8. > r.bottom() || y.max(to_y) + 8. < r.y {
            return;
        }
        let see = (color[3] as f32 * seen.min(seen_too)) as u8;
        let mut pen = self.pen(out, 0., 0., [color[0], color[1], color[2], see], width);
        let mut dice = Dice::new(e + 5000);
        let mut to: Vec<P> = vec![];
        // Links from one node share their trunk, so it has to sway the same way for all of them.
        let sway = |m: f32, v: f32| m + (v * 0.031 + m).sin() * 1.8;
        let every = if detail == 2 { 26. } else { 400. };
        if outline {
            to.push((x, y));
            if detail > 0 {
                // Only as much of the trunk as there's to see, in steps that are the same for all of them.
                let first = ((r.y - y) / every).floor().max(1.) as i32;
                let last = ((r.bottom().min(to_y - 4.) - y) / every).ceil() as i32;
                to.extend((first..last).map(|i| (sway(x, y + i as f32 * every), y + i as f32 * every)));
            }
            to.extend([(x, to_y), (to_x, to_y)]);
        } else if to_x - x > 60. {
            if detail == 0 {
                to = vec![(x, y), (to_x, to_y)];
            } else {
                pen.curve((x, y), (x + 80., y + dice.off(7.)), (to_x - 80., to_y + dice.off(7.)), (to_x, to_y), &mut to);
            }
        } else {
            let mut same = Dice::new(l.from + 900);
            let m = to_x - (to_x - x) / 2. + same.off(3.);
            let start = y + same.off(2.);
            let down = (to_y - y).signum();
            let bend = 14f32.min((to_y - y).abs() / 2.);
            if bend < 1. {
                to = vec![(x, start), (to_x, to_y)];
            } else if detail == 0 {
                to = vec![(x, y), (m, y), (m, to_y), (to_x, to_y)];
            } else {
                to.extend([(x, start), (m - bend, y), (m - bend * 0.3, y + down * bend * 0.3), (sway(m, y + down * bend), y + down * bend)]);
                let (low, high) = if down > 0. { (y + bend, to_y - bend) } else { (to_y + bend, y - bend) };
                let first = ((low.max(r.y - every)) / every).ceil() as i32;
                let last = ((high.min(r.bottom() + every)) / every).floor() as i32;
                let mut stops: Vec<P> = (first..=last).map(|i| i as f32 * every).filter(|&v| v > low && v < high).map(|v| (sway(m, v), v)).collect();
                if down < 0. {
                    stops.reverse();
                }
                to.extend(stops);
                to.extend([(sway(m, to_y - down * bend), to_y - down * bend), (m + bend * 0.3, to_y - down * bend * 0.3), (m + bend, to_y), (to_x, to_y)]);
            }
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

    pub fn boxes(&self, out: &mut Vec<Seg>, letters: &mut Vec<Letter>, t: &mut Type) {
        for &k in &self.shown.keys {
            let (b, seen) = (self.at)(k);
            if b.grow(12., 12.).meets(&self.region) {
                self.node(out, letters, t, k, b, seen);
            }
        }
        let c = self.inks;
        for (b, m) in self.lay.more.iter().zip(&self.shown.more) {
            if !b.meets(&self.region) {
                continue;
            }
            let mut p = self.pen(out, b.x, b.y, c.bg, 1.8);
            p.fill(0., 0., b.w, b.h);
            p.color = c.line;
            for side in p.square(b.w, b.h, &mut Dice::new(m.1)) {
                p.dashes(&side, 6., 6.);
            }
            let text = format!("{} more {}", m.2, if m.0 == DOWN { "under this" } else { "above this" });
            if t.scale > 0. && readable(SIZE[1], self.pixels) {
                self.write(letters, t, SMALL, &text, b.x + 14., b.y + 28., c.ink);
            }
        }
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
        let detail = detail(self.zoom);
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
        for (i, (font, text, x, y)) in l.lines.iter().enumerate() {
            let size = SIZE[*font as usize];
            if t.scale > 0. && readable(size, self.pixels) {
                self.write(letters, t, *font, text, b.x + x, b.y + y, words);
            } else {
                // Too small to read, so it's a scribble.
                p.color = mix(words, paper, 0.45);
                p.width = 3.;
                let long = (text.len() as f32 * size * 0.5).min(w - x - l.cut[DOWN] - 6.);
                let y = y - size * 0.3 + i as f32 * 0.;
                p.line((*x, y), (x + long, y));
            }
        }
        if t.scale > 0. && readable(SIZE[4], self.pixels) {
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
        if t.scale > 0. && readable(SIZE[NOTE as usize], self.pixels) {
            for (text, x, y) in lines {
                self.write(letters, t, NOTE, text, *x, *y, self.inks.blue);
            }
        }
    }
}
