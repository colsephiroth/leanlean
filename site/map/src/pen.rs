//! The pen. Every line has a little shake, and it's always the same shake for the same thing.

use crate::layout::Box;

/// A piece of a line, or a filled box if `r` is negative. This is what the graphics chip gets, 24 bytes each, and four times: once for each corner.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Seg {
    a: [f32; 2],
    b: [f32; 2],
    r: f32,
    color: [u8; 4],
}

pub type Color = [u8; 4];

pub fn mix(a: Color, b: Color, part: f32) -> Color {
    let m = |i: usize| (a[i] as f32 * part + b[i] as f32 * (1. - part)).round() as u8;
    [m(0), m(1), m(2), 255]
}

pub struct Dice(u32);

impl Dice {
    pub fn new(seed: usize) -> Dice {
        Dice((seed as u32 ^ 0x9e37_79b9).wrapping_mul(0x85eb_ca6b))
    }
    /// A number from 0 up to 1.
    pub fn roll(&mut self) -> f32 {
        self.0 = self.0.wrapping_add(0x6d2b_79f5);
        let mut t = (self.0 ^ self.0 >> 15).wrapping_mul(1 | self.0);
        t = t.wrapping_add((t ^ t >> 7).wrapping_mul(61 | t)) ^ t;
        ((t ^ t >> 14) >> 8) as f32 / 16_777_216.
    }
    /// A number up to `m` away from 0.
    pub fn off(&mut self, m: f32) -> f32 {
        (self.roll() - 0.5) * 2. * m
    }
}

pub type P = (f32, f32);

/// Draws into a list of pieces. `x` and `y` get added to everything.
pub struct Pen<'a> {
    pub out: &'a mut Vec<Seg>,
    pub x: f32,
    pub y: f32,
    pub color: Color,
    pub width: f32,
    /// How far a curve may be off, in units, so that it gets no more pieces than it needs.
    pub off: f32,
    /// Only pieces with their middle in here get drawn. The board is cut into tiles, and this way each piece belongs to one.
    pub tile: Option<Box>,
}

/// No piece of a line that's cut into tiles is longer than this.
pub const LONGEST: f32 = 200.;

impl Pen<'_> {
    pub fn line(&mut self, a: P, b: P) {
        self.seg(a, b, self.width / 2.);
    }

    fn seg(&mut self, a: P, b: P, r: f32) {
        let (x, y, color) = (self.x, self.y, self.color);
        let Some(tile) = self.tile else {
            self.out.extend([Seg { a: [a.0 + x, a.1 + y], b: [b.0 + x, b.1 + y], r, color }; 4]);
            return;
        };
        let n = ((b.0 - a.0).hypot(b.1 - a.1) / LONGEST).ceil().max(1.);
        let at = |i: f32| (a.0 + (b.0 - a.0) * i / n, a.1 + (b.1 - a.1) * i / n);
        for i in 0..n as usize {
            let (p, q, m) = (at(i as f32), at(i as f32 + 1.), at(i as f32 + 0.5));
            if tile.holds(m.0, m.1) {
                self.out.extend([Seg { a: [p.0 + x, p.1 + y], b: [q.0 + x, q.1 + y], r, color }; 4]);
            }
        }
    }

    pub fn path(&mut self, points: &[P]) {
        for w in points.windows(2) {
            self.line(w[0], w[1]);
        }
    }

    pub fn dashes(&mut self, points: &[P], on: f32, off: f32) {
        let mut at = 0.;
        for w in points.windows(2) {
            let (a, b) = (w[0], w[1]);
            let long = (b.0 - a.0).hypot(b.1 - a.1);
            let to = |t: f32| (a.0 + (b.0 - a.0) * t / long, a.1 + (b.1 - a.1) * t / long);
            let mut t = 0.;
            while t < long {
                let inside = at % (on + off);
                let next = if inside < on { on - inside } else { on + off - inside }.max(0.01).min(long - t);
                if inside < on {
                    self.line(to(t), to(t + next));
                }
                t += next.max(0.01);
                at += next.max(0.01);
            }
        }
    }

    pub fn fill(&mut self, x: f32, y: f32, w: f32, h: f32) {
        self.seg((x, y + h / 2.), (x + w, y + h / 2.), -h / 2.);
    }

    /// A box with round ends.
    pub fn fill_round(&mut self, w: f32, h: f32) {
        let r = (h / 2.).min(23.);
        self.seg((r, r), (w - r, r), r);
        if h > 2. * r {
            self.seg((r, h - r), (w - r, h - r), r);
            self.fill(0., r, w, h - 2. * r);
        }
    }

    pub fn curve(&self, a: P, b: P, c: P, d: P, to: &mut Vec<P>) {
        let bent = (a.0 - 2. * b.0 + c.0).hypot(a.1 - 2. * b.1 + c.1).max((b.0 - 2. * c.0 + d.0).hypot(b.1 - 2. * c.1 + d.1));
        let n = ((0.75 * bent / self.off).sqrt().ceil() as usize).clamp(1, 32);
        for i in if to.is_empty() { 0 } else { 1 }..=n {
            let t = i as f32 / n as f32;
            let s = 1. - t;
            let (p, q, u, v) = (s * s * s, 3. * s * s * t, 3. * s * t * t, t * t * t);
            to.push((a.0 * p + b.0 * q + c.0 * u + d.0 * v, a.1 * p + b.1 * q + c.1 * u + d.1 * v));
        }
    }

    /// One stroke, almost straight.
    pub fn stroke(&self, a: P, b: P, dice: &mut Dice, shake: f32) -> Vec<P> {
        let (dx, dy) = (b.0 - a.0, b.1 - a.1);
        let long = dx.hypot(dy);
        let (end, bow) = (shake.min(long / 12.), (shake * 1.4).min(long / 18.));
        let mut at = |t: f32, m: f32| (a.0 + dx * t + dice.off(m), a.1 + dy * t + dice.off(m));
        let (p, q, r, s) = (at(0., end), at(0.32, bow), at(0.7, bow), at(1., end));
        let mut to = vec![];
        self.curve(p, q, r, s, &mut to);
        to
    }

    /// The outline of a box: four strokes that go a little past the corners.
    pub fn square(&self, w: f32, h: f32, dice: &mut Dice) -> [Vec<P>; 4] {
        let over = 2.5f32.min(h / 12.);
        let mut z = || dice.roll() * over;
        let e: [f32; 8] = std::array::from_fn(|_| z());
        [
            self.stroke((-e[0], 0.), (w + e[1], 0.), dice, 1.6),
            self.stroke((w, -e[2]), (w, h + e[3]), dice, 1.6),
            self.stroke((w + e[4], h), (-e[5], h), dice, 1.6),
            self.stroke((0., h + e[6]), (0., -e[7]), dice, 1.6),
        ]
    }

    /// The outline of a box with round ends, in one go, a little past where it started.
    pub fn pill(&self, w: f32, h: f32, dice: &mut Dice) -> Vec<P> {
        let r = (h / 2.).min(22.);
        let m = 1.3f32.min(h / 18.);
        let mut p = |x: f32, y: f32| (x + dice.off(m), y + dice.off(m));
        let first = p(r, 0.);
        let stops = [
            (p(w / 2., -1.), p(w - r, 0.)),
            (p(w, 0.), p(w, r)),
            (p(w, h / 2.), p(w, h - r)),
            (p(w, h), p(w - r, h)),
            (p(w / 2., h + 1.), p(r, h)),
            (p(0., h), p(0., h - r)),
            (p(0., h / 2.), p(0., r)),
            (p(0., 0.), p(r + 14f32.min(w / 5.), -1.)),
        ];
        let (mut to, mut a) = (vec![], first);
        for (c, b) in stops {
            let part = |t: P| (t.0 + (c.0 - t.0) * 2. / 3., t.1 + (c.1 - t.1) * 2. / 3.);
            self.curve(a, part(a), part(b), b, &mut to);
            a = b;
        }
        to
    }

    /// Slanted strokes over a box, from the left up to `part` of its width.
    pub fn shade(&mut self, w: f32, h: f32, dice: &mut Dice, gap: f32, part: f32) {
        let w = w * part;
        // It's faint and wide, so nobody sees the corners.
        let off = self.off;
        self.off = off * 3.;
        let mut c = gap * 0.8;
        while c < w + h - gap * 0.4 {
            let (a, b) = ((c.min(w) - 1., 1f32.max(c - w)), (1f32.max(c - h), c.min(h) - 1.));
            let s = self.stroke(a, b, dice, 1.2);
            self.path(&s);
            c += gap * (0.85 + dice.roll() * 0.3);
        }
        self.off = off;
    }
}
