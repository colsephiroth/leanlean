//! The board in tiles. Each one is a list for the graphics chip that never changes, so moving the board only means drawing the same lists somewhere else.
//! Tiles get made a few at a time, and ahead of where you're going, so that no picture has to wait for many of them.

use crate::board::Level;
use crate::layout::Box;
use crate::pen::Seg;
use crate::text::Letter;

/// Nothing in a tile reaches further out of it than this: half of a box, or of the longest piece of a line, and a little more.
pub const OVER: f32 = 170.;
/// More tiles than this don't stay.
const KEEP: usize = 240;

/// Which tile: how much there is to see on it, and its column and row.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Spot {
    pub level: Level,
    x: i32,
    y: i32,
}

impl Spot {
    /// Everything with its middle in here belongs to it. Nothing means that all of the board does.
    pub fn region(&self) -> Option<Box> {
        self.level.side().map(|s| Box { x: self.x as f32 * s, y: self.y as f32 * s, w: s, h: s })
    }

    /// The tiles that one has to have to draw a part of the board.
    pub fn all(level: Level, view: &Box, board: &Box) -> Vec<Spot> {
        let Some(s) = level.side() else { return vec![Spot { level, x: 0, y: 0 }] };
        let v = view.grow(OVER, OVER);
        let b = board.grow(OVER, OVER);
        let span = |low: f32, high: f32| (low / s).floor() as i32..=(high / s).floor() as i32;
        let (xs, ys) = (span(v.x.max(b.x), v.right().min(b.right())), span(v.y.max(b.y), v.bottom().min(b.bottom())));
        ys.flat_map(|y| xs.clone().map(move |x| Spot { level, x, y })).collect()
    }
}

struct Tile {
    spot: Spot,
    used: u32,
}

/// The tiles that the graphics chip has. Each has a number, and a new one can get the number of one that's gone.
#[derive(Default)]
pub struct Tiles {
    list: Vec<Option<Tile>>,
    now: u32,
}

impl Tiles {
    /// The next picture.
    pub fn tick(&mut self) {
        self.now += 1;
    }

    pub fn clear(&mut self) {
        self.list.clear();
    }

    pub fn has(&self, spot: Spot) -> bool {
        self.list.iter().flatten().any(|t| t.spot == spot)
    }

    /// The numbers of some tiles, if all of them are there.
    pub fn find(&mut self, spots: &[Spot]) -> Option<Vec<usize>> {
        let found: Option<Vec<usize>> = spots.iter().map(|&s| self.list.iter().position(|t| t.as_ref().is_some_and(|t| t.spot == s))).collect();
        for &i in found.iter().flatten() {
            if let Some(t) = &mut self.list[i] {
                t.used = self.now;
            }
        }
        found
    }

    /// A number for a new tile.
    pub fn add(&mut self, spot: Spot) -> usize {
        let new = Some(Tile { spot, used: self.now });
        let i = if self.list.len() < KEEP {
            self.list.iter().position(|t| t.is_none()).unwrap_or(self.list.len())
        } else {
            (0..KEEP).min_by_key(|&i| self.list[i].as_ref().map_or(0, |t| t.used)).unwrap_or(0)
        };
        if i == self.list.len() {
            self.list.push(new);
        } else {
            self.list[i] = new;
        }
        i
    }
}

/// A list that's new for the graphics chip.
pub enum List {
    Faint(Vec<[f32; 4]>),
    Lines(Vec<Seg>),
    Letters(Vec<Letter>),
}

impl List {
    /// Where it is in memory, and how many things it has.
    pub fn place(&self) -> (usize, usize) {
        match self {
            List::Faint(l) => (l.as_ptr() as usize, l.len()),
            List::Lines(l) => (l.as_ptr() as usize, l.len() / 4),
            List::Letters(l) => (l.as_ptr() as usize, l.len() / 4),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tile_that_was_just_used_stays() {
        let mut t = Tiles::default();
        let level = Level::at(1., 1.);
        let spot = |x: i32| Spot { level, x, y: 0 };
        for x in 0..KEEP as i32 * 3 {
            t.tick();
            assert!(t.find(&[spot(0)]).is_some() || x == 0);
            t.add(spot(x));
            assert!(t.has(spot(x)));
        }
        assert_eq!(t.list.len(), KEEP);
    }

    #[test]
    fn tiles_cover_what_shows() {
        let board = Box { x: -100., y: -5000., w: 9000., h: 9000. };
        let view = Box { x: 700., y: -1200., w: 1500., h: 900. };
        let all = Spot::all(Level::at(1., 1.), &view, &board);
        for (x, y) in [(700. - OVER, -1200.), (2200., -300.), (1500., -700.)] {
            assert!(all.iter().any(|s| s.region().is_some_and(|r| r.holds(x, y))));
        }
        assert!(all.len() <= 12);
        assert_eq!(Spot::all(Level::far(), &view, &board).len(), 1);
    }
}
