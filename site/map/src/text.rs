//! Words on the board. The browser draws each letter once, at just the size that's needed, and we put them together from there.

use std::collections::BTreeMap;

/// A letter that the graphics chip copies from the sheet, 20 bytes each.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Letter {
    x: f32,
    y: f32,
    size: [u16; 2],
    from: [u16; 2],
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
    /// Draw a letter on the new sheet.
    safe fn letter(font: u32, a: u32, pixels: f32, x: f32, y: f32);
    safe fn sheet(width: u32, height: u32, done: u32);
}
#[cfg(not(target_arch = "wasm32"))]
fn measure(_: u32, _: u32, b: u32) -> f32 {
    if b == 0 { 50. } else { 100. }
}
#[cfg(not(target_arch = "wasm32"))]
fn letter(_: u32, _: u32, _: f32, _: f32, _: f32) {}
#[cfg(not(target_arch = "wasm32"))]
fn sheet(_: u32, _: u32, _: u32) {}

struct Glyph {
    wide: f32,
    /// Where it is on the sheet, once for each quarter of a pixel.
    at: [[u16; 2]; 4],
    size: [u16; 2],
}

#[derive(Default)]
pub struct Type {
    glyphs: BTreeMap<(u8, char), Glyph>,
    pairs: BTreeMap<(u8, char, char), f32>,
    /// Pixels for each unit on the sheet as it is. 0 means that there's none, or that it lacks a letter.
    pub scale: f32,
}

impl Type {
    fn wide(&mut self, font: u8, c: char) -> f32 {
        if let Some(g) = self.glyphs.get(&(font, c)) {
            return g.wide;
        }
        self.scale = 0.;
        let wide = measure(font as u32, c as u32, 0) * SIZE[font as usize] / 100.;
        self.glyphs.insert((font, c), Glyph { wide, at: [[0; 2]; 4], size: [0; 2] });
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

    /// Get every letter drawn at a new size, `scale` pixels for each unit.
    pub fn draw_sheet(&mut self, scale: f32) {
        const WIDTH: u32 = 2048;
        let many = if scale < 2. { 4 } else { 1 };
        let mut spots = vec![];
        let (mut x, mut y, mut row) = (0, 0, 0);
        for (&(font, _), g) in &mut self.glyphs {
            let pixels = SIZE[font as usize] * scale;
            let w = (g.wide * scale + pixels * 0.5).ceil() as u32 + 3;
            let h = (pixels * 1.5).ceil() as u32 + 2;
            g.size = [w as u16, h as u16];
            for i in 0..many {
                if x + w > WIDTH {
                    (x, y, row) = (0, y + row, 0);
                }
                g.at[i] = [x as u16, y as u16];
                x += w;
                row = row.max(h);
            }
            spots.push(pixels);
        }
        sheet(WIDTH, y + row, 0);
        for (i, (&(font, c), g)) in self.glyphs.iter().enumerate() {
            for (q, at) in g.at.iter().take(many).enumerate() {
                let x = at[0] as f32 + left(spots[i]) + q as f32 / 4.;
                letter(font as u32, c as u32, spots[i], x, at[1] as f32 + base(spots[i]));
            }
        }
        sheet(WIDTH, y + row, 1);
        self.scale = scale;
    }

    /// The largest scale whose sheet stays small enough.
    pub fn most(&self) -> f32 {
        let area: f32 = self.glyphs.iter().map(|(&(f, _), g)| (g.wide + SIZE[f as usize] * 0.5) * SIZE[f as usize] * 1.5).sum();
        (2048. * 3400. / area.max(1.)).sqrt()
    }

    /// Put a line down, with its left end and its baseline at a place in units.
    pub fn put(&mut self, out: &mut Vec<Letter>, font: u8, text: &str, x: f32, y: f32, color: [u8; 4]) {
        let steps = self.steps(font, text);
        let (s, pixels) = (self.scale, SIZE[font as usize] * self.scale);
        for (c, step) in text.chars().zip(steps) {
            if c == ' ' {
                continue;
            }
            let Some(g) = self.glyphs.get(&(font, c)) else { continue };
            let many = if s < 2. { 4. } else { 1. };
            let at = ((x + step) * s * many).round() / many;
            let quarter = ((at - at.floor()) * 4.) as usize;
            out.push(Letter {
                x: at.floor() - left(pixels),
                y: (y * s).round() - base(pixels),
                size: g.size,
                from: g.at[quarter.min(3)],
                color,
            });
        }
    }
}

fn left(pixels: f32) -> f32 {
    (pixels * 0.25).ceil() + 1.
}
fn base(pixels: f32) -> f32 {
    (pixels * 1.05).ceil() + 1.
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
}
