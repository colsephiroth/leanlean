//! The map of leanlean.fillinger.xyz: layout, drawing and hit-testing, without any packages from outside.
//!
//! The page (map.js) sends the graph and what fingers, mouse and keys do. It gets back lists of lines and letters, and hands them to the graphics chip as they are.
//! So all that goes through this file is numbers, and a few bytes in memory.

mod app;
mod board;
mod graph;
mod layout;
mod pen;
mod text;
mod tiles;

use app::{App, News, Picture};
use board::{Inks, INKS};
use graph::{Graph, Link, Node};
use layout::Box;
use std::cell::RefCell;

thread_local! {
    static APP: RefCell<Option<App>> = const { RefCell::new(None) };
    /// What the page writes into, and what it reads a picture from.
    static BYTES: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static PICTURE: RefCell<(Vec<f32>, Picture)> = RefCell::default();
}

fn with<T: Default>(f: impl FnOnce(&mut App) -> T) -> T {
    APP.with_borrow_mut(|a| a.as_mut().map(f).unwrap_or_default())
}

/// Room for `n` bytes from the page.
#[unsafe(no_mangle)]
pub extern "C" fn room(n: usize) -> *mut u8 {
    BYTES.with_borrow_mut(|b| {
        b.clear();
        b.resize(n, 0);
        b.as_mut_ptr()
    })
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn number(&mut self) -> usize {
        let (a, rest) = self.0.split_at(4);
        self.0 = rest;
        u32::from_le_bytes([a[0], a[1], a[2], a[3]]) as usize
    }
    fn text(&mut self) -> String {
        let n = self.number();
        let (a, rest) = self.0.split_at(n);
        self.0 = rest;
        String::from_utf8_lossy(a).into_owned()
    }
}

fn read(bytes: &[u8]) -> App {
    let mut r = Reader(bytes);
    let start = (0..r.number()).map(|_| r.number()).collect();
    let note = (0..r.number()).map(|_| r.text()).collect();
    let nodes = (0..r.number())
        .map(|_| {
            let kind = r.number();
            let is = |i: u32| kind >> i & 1 == 1;
            Node { look: kind as u8, idea: is(8), part: is(9), trusted: is(10), needs: r.number() as u32, name: r.text(), small: r.text(), ..Node::default() }
        })
        .collect();
    let links = (0..r.number()).map(|_| Link { from: r.number(), to: r.number(), by_hand: r.number() == 1 }).collect();
    App::new(Graph::new(nodes, links), start, note)
}

/// Read the graph that the page has written.
#[unsafe(no_mangle)]
pub extern "C" fn load() {
    let app = BYTES.with_borrow(|b| read(b));
    APP.set(Some(app));
}

/// Read the colors that the page has written, four bytes each. New fonts come this way, too.
#[unsafe(no_mangle)]
pub extern "C" fn look() {
    let c = BYTES.with_borrow(|b| std::array::from_fn::<_, INKS, _>(|i| std::array::from_fn(|j| b.get(i * 4 + j).copied().unwrap_or(255))));
    with(|a| {
        a.inks = Inks::new(c);
        a.again();
    });
}

/// The size of the screen, the real pixels for each of the page's, and the part of it that's free.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn resize(w: f64, h: f64, ratio: f64, x: f32, y: f32, fw: f32, fh: f32, touch: u32, calm: u32) {
    with(|a| a.resize(w, h, ratio, Box { x, y, w: fw.max(80.), h: fh.max(80.) }, touch == 1, calm == 1));
}

#[unsafe(no_mangle)]
pub extern "C" fn press(id: i32, x: f64, y: f64, now: f64) {
    with(|a| a.press(id, x, y, now));
}
#[unsafe(no_mangle)]
pub extern "C" fn moved(id: i32, x: f64, y: f64, now: f64) -> bool {
    with(|a| a.moved(id, x, y, now))
}
#[unsafe(no_mangle)]
pub extern "C" fn release(id: i32, now: f64, cancelled: u32) {
    with(|a| a.release(id, now, cancelled == 1));
}
#[unsafe(no_mangle)]
pub extern "C" fn leave() {
    with(|a| a.leave());
}
#[unsafe(no_mangle)]
pub extern "C" fn pan(x: f64, y: f64) {
    with(|a| a.pan(x, y));
}
#[unsafe(no_mangle)]
pub extern "C" fn zoom(by: f64, x: f64, y: f64, slowly: u32) {
    with(|a| a.zoom(by, x, y, slowly == 1));
}
#[unsafe(no_mangle)]
pub extern "C" fn zoom_step(by: f64) {
    with(|a| a.zoom_step(by));
}
#[unsafe(no_mangle)]
pub extern "C" fn fit() {
    with(|a| a.fit());
}
#[unsafe(no_mangle)]
pub extern "C" fn key(key: u32, now: f64) {
    with(|a| a.key(key, now));
}
#[unsafe(no_mangle)]
pub extern "C" fn go(k: usize) {
    with(|a| a.go(k));
}
#[unsafe(no_mangle)]
pub extern "C" fn show(k: usize) {
    with(|a| a.show(k, true));
}
#[unsafe(no_mangle)]
pub extern "C" fn everything() {
    with(|a| a.everything());
}
#[unsafe(no_mangle)]
pub extern "C" fn start_over() {
    with(|a| a.start_over());
}
#[unsafe(no_mangle)]
pub extern "C" fn filter(mask: u32) {
    with(|a| a.filter(mask));
}
/// Go to what's in front of the border (0), or to what's behind it (1).
#[unsafe(no_mangle)]
pub extern "C" fn side(trusted: u32) {
    with(|a| a.side(trusted == 1));
}
/// The filter: only what rests on one of these trusted ideas, one bit each.
#[unsafe(no_mangle)]
pub extern "C" fn mask() -> u32 {
    with(|a| a.folds.mask)
}
/// How many nodes hide in a direction. -1 means that it's unfolded, and -2 that there's nothing.
#[unsafe(no_mangle)]
pub extern "C" fn about(dir: usize, k: usize) -> i32 {
    with(|a| a.about(dir, k))
}

/// The next piece of news: its kind, the node, and one more number. 0 means that there's none.
#[unsafe(no_mangle)]
pub extern "C" fn news() -> u32 {
    let next = with(|a| if a.news.is_empty() { None } else { Some(a.news.remove(0)) });
    let (kind, k, more) = match next {
        None => return 0,
        Some(News::Board) => (1, 0, 0),
        Some(News::Open(k)) => (2, k, 0),
        Some(News::Move(k)) => (3, k, 0),
        Some(News::Over(k, part)) => (4, k, part),
        Some(News::Nothing) => (5, 0, 0),
        Some(News::Fold(k, dir)) => (6, k, dir as u32),
    };
    kind | more << 4 | (k as u32) << 8
}

/// Get more letters ready while nothing else happens. Says whether there's more to do.
#[unsafe(no_mangle)]
pub extern "C" fn prepare() -> bool {
    with(|a| a.prepare())
}

/// Make one picture, and say where it's written down:
/// - what's to do (1 is to draw it, 2 that the next picture will differ), how many lists are new, and how many tiles to draw
/// - the sheet of letters: where it is, its height, and the first and the last row that's new
/// - the scale, whether letters stand on whole pixels, the color of the faint links, and where these and the marks go
/// - how many boxes are in the window, and how many are unfolded
/// - where the border is, and whether it lies across
/// - then for each new list its number, where it is and how many things it has
/// - then for each tile its number, where it goes, how many parts of its boxes and of its letters to draw, and for each part where it starts and how many things it has
///
/// The lists stay where they are until the next picture.
#[unsafe(no_mangle)]
pub extern "C" fn picture(now: f64) -> *const f32 {
    let bits = |n: usize| f32::from_bits(n as u32);
    PICTURE.with_borrow_mut(|(to, last)| {
        to.clear();
        with(|a| {
            let p = a.picture(now);
            let (first, end) = a.letters.fresh.take().unwrap_or_default();
            let sheet = &a.letters.sheet;
            to.extend([p.paint as usize | (p.again as usize) << 1, p.new.len(), p.draw.len(), sheet.as_ptr() as usize, sheet.len() / text::WIDTH, first, end].map(bits));
            let [r, g, b, see] = p.faint;
            to.extend([p.scale, p.still as u32 as f32, r, g, b, see, p.marks.0, p.marks.1]);
            to.extend([p.boxes, a.unfolded()].map(bits));
            to.extend([p.shore.0, p.shore.1 as u32 as f32]);
            for (i, list) in &p.new {
                let (at, n) = list.place();
                to.extend([*i, at, n].map(bits));
            }
            for d in &p.draw {
                to.extend([bits(d.tile), d.x, d.y, bits(d.boxes.len()), bits(d.letters.len())]);
                to.extend(d.boxes.iter().chain(&d.letters).flat_map(|&(from, n)| [bits(from), bits(n)]));
            }
            *last = p;
        });
        to.as_ptr()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::tests::sample;

    fn app(w: f64) -> App {
        let mut a = App::new(sample(), vec![0, 1], vec!["Click a node.".into()]);
        a.inks = Inks::new([[9, 9, 9, 255]; INKS]);
        a.resize(w, 800., 2., Box { x: 0., y: 60., w: w as f32, h: 680. }, w < 700., false);
        a
    }

    /// Every way to use it, in an order that nobody would think of. Nothing may panic, and what's selected has to show.
    #[test]
    fn a_monkey_can_play_with_it() {
        for w in [390., 1440.] {
            let mut a = app(w);
            let mut dice = pen::Dice::new(3);
            let mut now = 0.;
            for _ in 0..3000 {
                now += 16.;
                let (x, y) = (dice.roll() as f64 * w, dice.roll() as f64 * 800.);
                let k = (dice.roll() * 400.) as usize;
                match (dice.roll() * 16.) as u32 {
                    0..=2 => {
                        a.press(1, x, y, now);
                        a.release(1, now + 9., false);
                    }
                    3 => a.press(1, x, y, now),
                    4 => a.press(2, x, y, now),
                    5 | 6 => _ = a.moved(1, x, y, now),
                    7 => _ = a.moved(2, x, y, now),
                    8 => a.release(1, now, false),
                    9 => a.release(2, now, true),
                    10 => a.key((dice.roll() * 9.) as u32, now),
                    11 => a.zoom(dice.roll() as f64 * 2. + 0.1, x, y, dice.roll() > 0.5),
                    12 => a.go(k),
                    13 => match (dice.roll() * 6.) as u32 {
                        0 => a.everything(),
                        1 => a.start_over(),
                        2 => a.filter(k as u32 % 32),
                        _ => a.fit(),
                    },
                    _ => {}
                }
                let p = a.picture(now);
                assert!(p.scale.is_finite() && p.scale > 0. && p.draw.iter().all(|d| d.x.is_finite() && d.y.is_finite()));
                assert!(!p.draw.is_empty());
            }
        }
    }

    /// One turn of the wheel after a pause, with the mouse moving all the time: the zoom grows softly, picture by picture, and gets where it should.
    #[test]
    fn the_wheel_zooms_evenly() {
        let mut a = app(1440.);
        for t in 0..60 {
            a.picture(t as f64 * 16.);
        }
        let first = a.picture(5000.).scale;
        a.moved(1, 700., 400., 9000.);
        a.zoom(1.25, 700., 400., true);
        let mut last = first;
        for i in 1..120 {
            let now = 9000. + i as f64 * 5.5;
            a.moved(1, 700. + (i % 2) as f64, 400., now - 0.5);
            let z = a.picture(now).scale;
            assert!(z >= last && z / last < 1.03, "picture {i}: from {last} to {z}");
            last = z;
        }
        assert!((last / first - 1.25).abs() < 1e-3);
    }

    /// The board stays where a mouse lets go of it.
    #[test]
    fn a_mouse_puts_the_board_down() {
        let mut a = app(1440.);
        a.picture(0.);
        a.press(1, 700., 400., 1000.);
        for i in 1..20 {
            a.moved(1, 700. + i as f64 * 10., 400., 1000. + i as f64 * 8.);
        }
        a.release(1, 1155., false);
        let place = |p: app::Picture| (p.draw[0].x, p.draw[0].y);
        let first = place(a.picture(1160.));
        assert!((1..50).all(|i| place(a.picture(1160. + i as f64 * 8.)) == first));
    }

    /// It starts with the whole map in view, in any window. That stays so when the window changes, until somebody moves the board.
    #[test]
    fn it_starts_with_all_of_it() {
        for (w, h) in [(390., 844.), (820., 1100.), (1024., 600.), (1440., 900.), (2560., 1300.), (3840., 2000.)] {
            let mut a = app(1440.);
            let size = |a: &mut App, w: f64, h: f64| a.resize(w, h, 1., Box { x: 0., y: 60., w: w as f32, h: h as f32 - 120. }, w < 700., false);
            size(&mut a, w, h);
            // It moves by whole pixels only once it has been still for a moment.
            a.picture(0.);
            let start = a.picture(500.);
            a.fit();
            let all = (1..60).map(|t| a.picture(500. + t as f64 * 16.)).last().unwrap();
            assert_eq!((start.scale, start.draw[0].x, start.draw[0].y), (all.scale, all.draw[0].x, all.draw[0].y));
            // Moved, it stays where it is.
            a.press(1, 200., 300., 2000.);
            a.moved(1, 260., 340., 2050.);
            a.release(1, 2400., false);
            let here = a.picture(4000.).scale;
            size(&mut a, w, h - 100.);
            assert_eq!(a.picture(4010.).scale, here);
        }
    }

    #[test]
    fn a_click_opens_the_node_under_it() {
        let mut a = app(1440.);
        a.go(200);
        for t in 0..60 {
            a.picture(t as f64 * 16.);
        }
        a.news.clear();
        // `go` puts it at 0.4 across and 0.36 down the free part, or leaves it where it can be seen.
        let mut found = false;
        for y in 0..80 {
            for x in 0..144 {
                a.press(1, x as f64 * 10., y as f64 * 10., 1000.);
                a.release(1, 1001., true);
                found |= a.moved(9, x as f64 * 10., y as f64 * 10., 1000.) && a.news.pop() == Some(News::Over(200, 0));
            }
        }
        assert!(found);
    }
}
