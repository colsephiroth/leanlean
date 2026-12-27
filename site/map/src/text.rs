//! Words on the board. The browser draws each letter once, and we work out how far each point of it is from the letter's edge.
//! From that the graphics chip draws it sharp at any size, so nothing has to be drawn again when you zoom.

use std::collections::BTreeMap;

/// A letter that the graphics chip draws from the sheet, 20 bytes each. It gets each one four times, once for each corner.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Letter {
    /// The left edge of its place on the sheet, and the line that it stands on.
    x: f32,
    y: f32,
    size: [u16; 2],
    from: [u16; 2],
    /// The last number isn't part of the color: it says how far its place goes up from the line, in pixels of the sheet.
    color: [u8; 4],
}

/// The fonts, in the order that map.js has them: names, small lines, code, headings, numbers and the note.
pub const SIZE: [f32; 6] = [15., 13., 13., 22., 14., 23.];
pub const LINE: [f32; 6] = [18.5, 16., 17., 22.5, 17., 27.];
pub const NAME: u8 = 0;
pub const SMALL: u8 = 1;
pub const CODE: u8 = 2;
pub const HEAD: u8 = 3;
pub const NUMBER: u8 = 4;
pub const NOTE: u8 = 5;

#[link(wasm_import_module = "map")]
#[cfg(target_arch = "wasm32")]
unsafe extern "C" {
    /// How wide one or two letters are, in a font with 100 pixels.
    safe fn measure(font: u32, a: u32, b: u32) -> f32;
    /// Draw a letter in a box of `w` by `h` pixels, at a place in it, and write how white each pixel is.
    fn letter(font: u32, a: u32, pixels: f32, x: f32, y: f32, w: u32, h: u32, to: *mut u8);
}
#[cfg(not(target_arch = "wasm32"))]
fn measure(_: u32, _: u32, b: u32) -> f32 {
    if b == 0 { 50. } else { 100. }
}
#[cfg(not(target_arch = "wasm32"))]
unsafe fn letter(_: u32, _: u32, _: f32, _: f32, _: f32, _: u32, _: u32, _: *mut u8) {}

/// Pixels on the sheet for each unit on the board.
pub const SHEET: f32 = 4.;
/// The sheet knows distances up to this many pixels.
pub const FAR: usize = 8;
pub const WIDTH: usize = 2048;

#[derive(Default)]
struct Glyph {
    wide: f32,
    /// Whether it's on the sheet yet, and where.
    there: bool,
    at: [u16; 2],
    size: [u16; 2],
    /// How far its place goes to the left and up from where the letter starts.
    left: i32,
    up: i32,
}

#[derive(Default)]
pub struct Type {
    glyphs: BTreeMap<(u8, char), Glyph>,
    pairs: BTreeMap<(u8, char, char), f32>,
    /// The sheet, a byte for each pixel: 0 is far outside a letter, 255 far inside.
    pub sheet: Vec<u8>,
    /// Where the next letter goes, and how high this row is.
    next: (usize, usize, usize),
    /// The rows that the graphics chip doesn't have yet.
    pub fresh: Option<(usize, usize)>,
}

impl Type {
    fn wide(&mut self, font: u8, c: char) -> f32 {
        if let Some(g) = self.glyphs.get(&(font, c)) {
            return g.wide;
        }
        let wide = measure(font as u32, c as u32, 0) * SIZE[font as usize] / 100.;
        self.glyphs.insert((font, c), Glyph { wide, ..Glyph::default() });
        wide
    }

    /// Where each letter of a line starts, and where the line ends.
    pub fn steps(&mut self, font: u8, text: &str) -> Vec<f32> {
        let (mut x, mut last, mut to) = (0., None, vec![]);
        for c in text.chars() {
            let wide = self.wide(font, c);
            if let Some(l) = last
                && font != CODE
            {
                let known = self.pairs.get(&(font, l, c)).copied();
                x += known.unwrap_or_else(|| {
                    let both = measure(font as u32, l as u32, c as u32) * SIZE[font as usize] / 100.;
                    let near = both - self.wide(font, l) - wide;
                    self.pairs.insert((font, l, c), near);
                    near
                });
            }
            to.push(x);
            x += wide;
            last = Some(c);
        }
        to.push(x);
        to
    }

    pub fn long(&mut self, font: u8, text: &str) -> f32 {
        *self.steps(font, text).last().unwrap_or(&0.)
    }

    /// Break a text into lines that fit.
    pub fn wrap(&mut self, font: u8, text: &str, room: f32) -> Vec<String> {
        let chars: Vec<char> = text.chars().collect();
        let (mut lines, mut from) = (vec![], 0);
        while from < chars.len() {
            let rest: String = chars[from..].iter().collect();
            let steps = self.steps(font, &rest);
            let mut n = steps.iter().skip(1).take_while(|&&x| x <= room).count().max(1);
            if from + n < chars.len() {
                // The best place to break: after a space or a dot, or else before a capital.
                let good = |i: usize, how: usize| {
                    let (a, b) = (chars[from + i - 1], chars[from + i]);
                    match how {
                        0 => a == ' ' || font == CODE && a == '.' && i * 3 > n,
                        _ => font == CODE && i * 3 > n && (a == '_' || a.is_lowercase() && b.is_uppercase()),
                    }
                };
                n = (0..2).find_map(|how| (1..=n).rev().find(|&i| good(i, how))).unwrap_or(n);
            }
            lines.push(rest.chars().take(n).collect::<String>().trim_end().to_string());
            from += n;
        }
        lines
    }

    /// Get a letter onto the sheet, if it isn't there yet.
    fn cut(&mut self, font: u8, c: char) {
        let wide = self.wide(font, c);
        if c == ' ' || self.glyphs[&(font, c)].there {
            return;
        }
        // Handwriting goes over its edges, so there's room for that.
        let pixels = SIZE[font as usize] * SHEET;
        let (left, up) = ((pixels * 0.3).ceil() as usize + FAR, (pixels * 1.1).ceil() as usize + FAR);
        let (w, h) = ((wide * SHEET).ceil() as usize + 2 * left, up + (pixels * 0.45).ceil() as usize + FAR);
        let mut white = vec![0; w * h];
        unsafe { letter(font as u32, c as u32, pixels, left as f32, up as f32, w as u32, h as u32, white.as_mut_ptr()) };

        // Only what has ink on it, and what's near.
        let rows = |y: usize| white[y * w..][..w].iter().any(|&v| v > 0);
        let cols = |x: usize| (0..h).any(|y| white[y * w + x] > 0);
        let (Some(y0), Some(y1)) = ((0..h).find(|&y| rows(y)), (0..h).rfind(|&y| rows(y))) else {
            self.glyphs.entry((font, c)).and_modify(|g| g.there = true);
            return;
        };
        let (x0, x1) = ((0..w).find(|&x| cols(x)).unwrap_or(0), (0..w).rfind(|&x| cols(x)).unwrap_or(0));
        let (x0, y0) = (x0.saturating_sub(FAR), y0.saturating_sub(FAR));
        let (x1, y1) = ((x1 + FAR + 1).min(w), (y1 + FAR + 1).min(h));
        let part: Vec<u8> = (y0..y1).flat_map(|y| white[y * w + x0..y * w + x1].iter().copied()).collect();
        let (w, h) = (x1 - x0, y1 - y0);
        let far = distances(&part, w, h);

        let (mut x, mut y, mut row) = self.next;
        if x + w > WIDTH {
            (x, y, row) = (0, y + row, 0);
        }
        self.next = (x + w, y, row.max(h));
        while self.sheet.len() < (y + h) * WIDTH {
            // Twice as high, and the graphics chip gets all of it again.
            let high = (self.sheet.len() / WIDTH * 2).max(1024);
            self.sheet.resize(high * WIDTH, 0);
            self.fresh = Some((0, high));
        }
        for (i, line) in far.chunks(w).enumerate() {
            self.sheet[(y + i) * WIDTH + x..][..w].copy_from_slice(line);
        }
        let (a, b) = self.fresh.unwrap_or((y, y + h));
        self.fresh = Some((a.min(y), b.max(y + h)));
        self.glyphs.entry((font, c)).and_modify(|g| {
            (g.there, g.at, g.size) = (true, [x as u16, y as u16], [w as u16, h as u16]);
            (g.left, g.up) = (left as i32 - x0 as i32, up as i32 - y0 as i32);
        });
    }

    /// Have a line's letters ready before anybody needs them.
    pub fn ready(&mut self, font: u8, text: &str) {
        for c in text.chars() {
            self.cut(font, c);
        }
    }

    /// Put a line down, with its left end and its baseline at a place in units.
    pub fn put(&mut self, out: &mut Vec<Letter>, font: u8, text: &str, x: f32, y: f32, color: [u8; 4]) {
        let steps = self.steps(font, text);
        for (c, step) in text.chars().zip(steps) {
            self.cut(font, c);
            let Some(g) = self.glyphs.get(&(font, c)).filter(|g| g.size[0] > 0) else { continue };
            let [r, green, b, _] = color;
            let one = Letter { x: x + step - g.left as f32 / SHEET, y, size: g.size, from: g.at, color: [r, green, b, g.up.clamp(0, 255) as u8] };
            out.extend([one; 4]);
        }
    }
}

/// How far each pixel is from the edge of what's white: 0 is far outside, 255 far inside, and the edge is in the middle.
/// A half white pixel lies on the edge, so the edge is exact to a part of a pixel.
fn distances(white: &[u8], w: usize, h: usize) -> Vec<u8> {
    const NEVER: f32 = 1e12;
    let start = |inside: bool| -> Vec<f32> {
        let one = |&v: &u8| {
            let v = if inside { 1. - v as f32 / 255. } else { v as f32 / 255. };
            // 0 for a pixel that's all white, and for one on the edge how far its middle is from it.
            if v >= 1. { 0. } else if v <= 0. { NEVER } else { (0.5 - v).max(0.).powi(2) }
        };
        white.iter().map(one).collect()
    };
    let (mut out, mut into) = (start(false), start(true));
    let mut line = Line::new(w.max(h));
    for grid in [&mut out, &mut into] {
        for x in 0..w {
            line.nearest(grid, x, w, h);
        }
        for y in 0..h {
            line.nearest(grid, y * w, 1, w);
        }
    }
    out.iter().zip(&into).map(|(o, i)| ((0.5 - (o.sqrt() - i.sqrt()) / (2 * FAR) as f32) * 255.).round().clamp(0., 255.) as u8).collect()
}

/// Room for one row or column.
struct Line {
    from: Vec<f32>,
    low: Vec<usize>,
    edge: Vec<f32>,
}

impl Line {
    fn new(n: usize) -> Line {
        Line { from: vec![0.; n], low: vec![0; n], edge: vec![0.; n + 1] }
    }

    /// For each place in a row, the smallest square of a distance to a place, plus what stands there. That's the lowest of many parabolas (Felzenszwalb and Huttenlocher).
    fn nearest(&mut self, grid: &mut [f32], at: usize, step: usize, n: usize) {
        let f = &mut self.from;
        for i in 0..n {
            f[i] = grid[at + i * step];
        }
        let mut k = 0;
        self.low[0] = 0;
        (self.edge[0], self.edge[1]) = (f32::NEG_INFINITY, f32::INFINITY);
        for q in 1..n {
            loop {
                let p = self.low[k];
                let meet = ((f[q] - f[p]) / (q - p) as f32 + (q + p) as f32) / 2.;
                if meet > self.edge[k] || k == 0 {
                    k = if meet > self.edge[k] { k + 1 } else { 0 };
                    self.low[k] = q;
                    self.edge[k] = if k == 0 { f32::NEG_INFINITY } else { meet };
                    self.edge[k + 1] = f32::INFINITY;
                    break;
                }
                k -= 1;
            }
        }
        k = 0;
        for q in 0..n {
            while self.edge[k + 1] < q as f32 {
                k += 1;
            }
            let p = self.low[k];
            grid[at + q * step] = (q as f32 - p as f32).powi(2) + f[p];
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_break_where_a_reader_would() {
        let mut t = Type::default();
        // Each letter is half as wide as the font is high.
        assert_eq!(t.wrap(NAME, "Look at ordinary values", 90.), ["Look at", "ordinary", "values"]);
        assert_eq!(t.wrap(CODE, "Program.keepsEverything", 78.), ["Program.", "keeps", "Everything"]);
        assert_eq!(t.wrap(CODE, "abcdefghijkl", 40.), ["abcdef", "ghijkl"]);
    }

    #[test]
    fn distances_are_what_a_ruler_says() {
        // A white block from 10 to 20 in both directions, in a box of 30.
        let white: Vec<u8> = (0..900).map(|i| if (10..20).contains(&(i % 30)) && (10..20).contains(&(i / 30)) { 255 } else { 0 }).collect();
        let far = distances(&white, 30, 30);
        let says = |x: usize, y: usize| (far[y * 30 + x] as f32 / 255. - 0.5) * 2. * FAR as f32;
        for (x, y, d) in [(14, 14, 5.), (10, 14, 1.), (9, 14, -1.), (4, 14, -6.), (6, 6, -5.66), (0, 0, -8.)] {
            assert!((says(x, y) - d).abs() < 0.1, "{x} {y}: {} and not {d}", says(x, y));
        }
    }
}
