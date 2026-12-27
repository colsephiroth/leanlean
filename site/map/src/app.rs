//! The map as an app: what's selected, where the camera is, and what fingers, mouse and keys do.

use crate::board::{faint, label, Inks, Label, Level, Part, Scene};
use crate::graph::{Folds, Graph, Shown, DOWN, UP};
use crate::layout::{layout, width, Box, Layout, MANY};
use crate::text::{Type, LINE, NOTE};
use crate::tiles::{List, Spot, Tiles};

/// What the page gets told.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum News {
    /// Somebody pressed the board itself.
    Board,
    /// Show this node's details.
    Open(usize),
    /// The keyboard went to this node.
    Move(usize),
    /// The mouse is over this node and this part of it: 0 is the node, 1 its right number, 2 its left one, 3 "more".
    Over(usize, u32),
    Nothing,
    /// A node got folded or unfolded.
    Fold(usize, usize),
}

#[derive(Clone, Copy, PartialEq)]
enum Hit {
    Node(usize),
    Number(usize, usize),
    More(usize),
}

#[derive(Clone, Copy, Default, PartialEq)]
struct Camera {
    x: f64,
    y: f64,
    z: f64,
}

#[derive(Clone, Copy)]
enum Motion {
    Rest,
    Fly { from: Camera, to: Camera, since: f64, long: f64 },
    /// Zoom towards a point that stays where it is on the screen, like a spring does it: it starts softly, and one more turn of the wheel only pulls further. `speed` is how fast the logarithm of the zoom changes.
    Zoom { to: f64, speed: f64, at: (f64, f64), over: (f64, f64) },
    Glide { x: f64, y: f64 },
}

struct Finger {
    id: i32,
    x: f64,
    y: f64,
}

/// For which part of the board and which zoom the marks are, and the point that their numbers count from.
struct Marked {
    region: Box,
    origin: (f32, f32),
    zoom: f64,
    far: bool,
}

/// A tile, where it goes, and which parts of its lists are inside the window: where each one starts, and how many things it has.
#[derive(Clone, PartialEq, Default)]
pub struct Draw {
    pub tile: usize,
    pub x: f32,
    pub y: f32,
    pub boxes: Vec<(usize, usize)>,
    pub letters: Vec<(usize, usize)>,
}

/// What one picture needs. The lists in `new` are for the graphics chip to keep, and it draws the tiles in `draw`, from the back to the front.
#[derive(Default)]
pub struct Picture {
    /// If nothing's different, the last picture can stay.
    pub paint: bool,
    pub again: bool,
    /// Each list has a number: 0 is the faint links, 1 the marks, and tile `i` has 2 + 3i for its lines, 3 + 3i for its boxes and 4 + 3i for its letters.
    pub new: Vec<(usize, List)>,
    pub draw: Vec<Draw>,
    /// How many boxes that is.
    pub boxes: usize,
    pub marks: (f32, f32),
    /// Where the border is, in real pixels from the left, or from the top in an outline. Not a number means that there's none.
    pub shore: (f32, bool),
    pub scale: f32,
    /// Letters stand on whole pixels while the zoom rests.
    pub still: bool,
    /// The color of the faint links.
    pub faint: [f32; 4],
}

const EVERYWHERE: Box = Box { x: -1e9, y: -1e9, w: 2e9, h: 2e9 };
const FOLD: f64 = 240.;
const MOST: f64 = 3.;
/// How hard the wheel pulls: one turn of it is nearly done after 5 / SPRING milliseconds.
const SPRING: f64 = 0.032;
/// With more nodes than this, nothing slides when something gets folded.
const STILL: usize = 700;
/// How long new tiles may take in one picture, in milliseconds, and how long those that nobody sees yet.
const NOW: f64 = 3.;
const AHEAD: f64 = 1.5;

#[link(wasm_import_module = "map")]
#[cfg(target_arch = "wasm32")]
unsafe extern "C" {
    /// Milliseconds.
    safe fn clock() -> f64;
}
#[cfg(not(target_arch = "wasm32"))]
fn clock() -> f64 {
    0.
}

pub struct App {
    g: Graph,
    start: Vec<usize>,
    note: Vec<String>,
    note_lines: Vec<(String, f32, f32)>,
    pub folds: Folds,
    shown: Shown,
    lay: Layout,
    labels: Vec<Label>,
    pub letters: Type,
    pub inks: Inks,
    screen: (f64, f64),
    ratio: f64,
    /// The part of the screen that nothing covers.
    free: Box,
    calm: bool,
    touch: bool,
    camera: Camera,
    motion: Motion,
    last: f64,
    /// When the board last moved by itself. Only pictures and the start of a motion set it, and never the mouse: a motion goes on at its own pace while you do something else.
    moved: f64,
    zoomed: f64,
    /// The camera from the last time that all of it was in view. While it's still the same, nobody has moved the board.
    all: Option<Camera>,
    chosen: Option<usize>,
    over: Option<Hit>,
    /// Where the nodes slide from, and since when.
    slide: Option<(Vec<Option<(f32, f32)>>, f64)>,
    /// Where the border slides from.
    shore: Option<f32>,
    marked: Option<Marked>,
    /// Something else is selected or under the mouse now.
    stale: bool,
    tiles: Tiles,
    /// Tile 0 isn't one of the grid's: while the nodes slide, it has all that shows, made anew for each picture. This is where it was.
    loose: Option<(Box, (f32, f32))>,
    /// The level that the last picture had.
    level: Level,
    /// What the labels were made for.
    fits: (f32, bool),
    /// How many labels are ready before anybody needs them.
    ahead: usize,
    last_draw: (Vec<Draw>, [f32; 4]),
    /// The boxes in the lists of each tile.
    parts: Vec<Vec<Part>>,
    fingers: Vec<Finger>,
    dragged: bool,
    trail: Vec<(f64, f64, f64)>,
    pressed: f64,
    pub news: Vec<News>,
}

fn ease(t: f64) -> f64 {
    1. - (1. - t.clamp(0., 1.)).powi(3)
}

impl App {
    pub fn new(g: Graph, start: Vec<usize>, note: Vec<String>) -> App {
        let folds = Folds::start(&g, &start);
        App {
            labels: vec![Label::default(); g.nodes.len()],
            g,
            start,
            note,
            note_lines: vec![],
            folds,
            shown: Shown::default(),
            lay: Layout::default(),
            letters: Type::default(),
            inks: Inks::default(),
            screen: (0., 0.),
            ratio: 1.,
            free: Box::default(),
            calm: false,
            touch: false,
            camera: Camera { x: 0., y: 0., z: 1. },
            motion: Motion::Rest,
            last: 0.,
            moved: 0.,
            zoomed: 0.,
            all: None,
            chosen: None,
            over: None,
            slide: None,
            shore: None,
            marked: None,
            stale: false,
            tiles: Tiles::default(),
            loose: None,
            level: Level::far(),
            fits: (0., false),
            ahead: 0,
            last_draw: Default::default(),
            parts: vec![],
            fingers: vec![],
            dragged: false,
            trail: vec![],
            pressed: 0.,
            news: vec![],
        }
    }

    // ---- what shows

    /// Work out again what shows and where. With `keep`, that node stays where it is on the screen.
    fn refresh(&mut self, keep: Option<usize>) {
        if self.screen.0 < 1. {
            return;
        }
        let before: Vec<Option<(f32, f32)>> = (0..self.g.nodes.len()).map(|k| self.shown.has(k).then(|| (self.place(k).0.x, self.place(k).0.y))).collect();
        let (shore, turned) = (self.lay.shore, self.lay.outline);
        self.shown = self.folds.shown(&self.g);
        let outline = self.outline();
        let fits = (width(outline, self.screen.0 as f32), self.touch);
        if self.fits != fits {
            self.labels.fill(Label::default());
            (self.fits, self.ahead) = (fits, 0);
        }
        for i in 0..self.shown.keys.len() {
            let k = self.shown.keys[i];
            let numbers = [DOWN, UP].map(|dir| self.number(dir, k));
            self.fit_label(k, numbers);
        }
        let labels = &self.labels;
        self.lay = layout(&self.g, &self.shown, outline, self.screen.0 as f32, &|k| labels[k].h);
        self.write_note();

        let mut by = (0., 0.);
        if let Some(k) = keep
            && let Some(old) = before[k]
            && self.shown.has(k)
        {
            by = (self.lay.at[k].x - old.0, self.lay.at[k].y - old.1);
            self.camera.x += by.0 as f64;
            self.camera.y += by.1 as f64;
            self.motion = Motion::Rest;
        }
        let from: Vec<Option<(f32, f32)>> = before.into_iter().map(|o| o.map(|(x, y)| (x + by.0, y + by.1))).collect();
        let moves = !self.calm && self.shown.keys.len() <= STILL && from.iter().any(|o| o.is_some());
        self.slide = moves.then_some((from, self.time()));
        self.shore = shore.filter(|_| moves && turned == outline).map(|v| v + if outline { by.1 } else { by.0 });
        self.tiles.clear();
        (self.loose, self.marked) = (None, None);
        self.over = None;
    }

    fn fit_label(&mut self, k: usize, numbers: [String; 2]) {
        if !self.labels[k].is_for(&numbers) {
            self.labels[k] = label(&mut self.letters, &self.g, k, self.fits.0, self.fits.1, numbers);
        }
    }

    /// While nothing else happens: measure more words and get their letters onto the sheet, so that unfolding doesn't have to. Says whether there's more to do.
    pub fn prepare(&mut self) -> bool {
        let start = clock();
        while self.screen.0 >= 1. && self.ahead < self.g.nodes.len() {
            let k = self.ahead;
            let numbers = [DOWN, UP].map(|dir| if self.g.nodes[k].next[dir].is_empty() { String::new() } else { "+".to_string() });
            if !self.shown.has(k) {
                self.fit_label(k, numbers);
            }
            self.labels[k].ready(&mut self.letters);
            self.ahead += 1;
            if clock() - start > 4. {
                return true;
            }
        }
        false
    }

    /// A narrow screen gets an outline, but not for a crowd: that would be a mile long.
    fn outline(&self) -> bool {
        self.screen.0 < 700. && self.shown.keys.len() <= MANY
    }

    fn number(&self, dir: usize, k: usize) -> String {
        // On something trusted, the left number says how many parts rest on it. Pressing it leaves only those.
        if let (UP, Some(bit)) = (dir, self.g.bit(k)) {
            return if self.folds.mask == bit { "–".to_string() } else { self.g.resting(bit).to_string() };
        }
        if self.g.nodes[k].next[dir].is_empty() {
            return String::new();
        }
        let hidden = self.shown.hidden(&self.g, dir, k);
        if self.folds.is_open(&self.shown, dir, k) {
            "–".to_string()
        } else if hidden > 0 {
            format!("+{hidden}")
        } else {
            "+".to_string()
        }
    }

    /// The note goes under all the nodes, or above them on a narrow screen. It's as wide as they are, because each line of it makes all of the map a bit smaller.
    fn write_note(&mut self) {
        self.note_lines.clear();
        if self.lay.tops.first() != Some(&0) {
            return;
        }
        let high = LINE[NOTE as usize];
        let room = if self.outline() { width(true, self.screen.0 as f32) + 50. } else { self.lay.all.right() };
        let mut y = 0.;
        for part in &self.note {
            for line in self.letters.wrap(NOTE, part, room) {
                self.note_lines.push((line, 0., y));
                y += high;
            }
            y += 9.;
        }
        let down = if self.outline() { self.lay.all.y - y - 2. + high * 0.75 } else { self.lay.all.bottom() + 36. + high * 0.75 };
        for l in &mut self.note_lines {
            l.2 += down;
        }
        let note = Box { x: 0., y: down - high, w: room, h: y + high * 0.5 };
        self.lay.all = self.lay.all.join(&note);
    }

    /// Where a node is right now, and how much of it has appeared.
    fn place(&self, k: usize) -> (Box, f32) {
        let mut b = self.lay.at.get(k).copied().unwrap_or_default();
        if let Some((from, since)) = &self.slide {
            let t = ease((self.last - since) / FOLD) as f32;
            match from[k] {
                Some((x, y)) => {
                    b.x = x + (b.x - x) * t;
                    b.y = y + (b.y - y) * t;
                }
                None => return (b, t),
            }
        }
        (b, 1.)
    }

    /// Where the border is right now.
    fn shore(&self) -> Option<f32> {
        let to = self.lay.shore?;
        Some(match (&self.slide, self.shore) {
            (Some((_, since)), Some(from)) => from + (to - from) * ease((self.last - since) / FOLD) as f32,
            _ => to,
        })
    }

    // ---- what the page asks for

    pub fn resize(&mut self, w: f64, h: f64, ratio: f64, free: Box, touch: bool, calm: bool) {
        let first = self.screen.0 < 1.;
        let changed = (w, touch) != (self.screen.0, self.touch);
        // A canvas with a new size is empty.
        (self.marked, self.last_draw) = (None, Default::default());
        (self.screen, self.ratio, self.free, self.touch, self.calm) = ((w, h), ratio, free, touch, calm);
        if first || changed {
            self.shown = Shown::default();
            self.refresh(None);
        }
        // Whoever still has all of it in view keeps that, also in a window with a new size.
        if first || self.chosen.is_none() && self.all == Some(self.camera) {
            self.home();
        } else if changed && self.chosen.is_some() {
            self.show(self.chosen.unwrap_or(0), true);
        }
    }

    /// The fonts or the colors are new.
    pub fn again(&mut self) {
        self.letters = Type::default();
        self.fits = (0., false);
        self.last_draw = Default::default();
        self.refresh(None);
        self.slide = None;
    }

    pub fn start_over(&mut self) {
        self.folds = Folds::start(&self.g, &self.start);
        self.chosen = None;
        self.shown = Shown::default();
        self.refresh(None);
        self.home();
    }

    pub fn everything(&mut self) {
        self.folds = Folds::all(&self.g);
        self.refresh(None);
        self.fit();
    }

    pub fn filter(&mut self, mask: u32) {
        self.folds = if mask == 0 { Folds::start(&self.g, &self.start) } else { Folds::filter(&self.g, mask) };
        self.chosen = self.chosen.filter(|&k| self.folds.shown(&self.g).has(k));
        self.shown = Shown::default();
        self.refresh(None);
        self.home();
    }

    /// Select a node, and unfold the way to it if that's needed.
    pub fn go(&mut self, k: usize) {
        if k >= self.g.nodes.len() {
            return;
        }
        if !self.shown.has(k) {
            self.folds.reach(&self.g, k, &self.start);
            self.refresh(None);
        }
        self.choose(k);
        self.show(k, false);
    }

    fn choose(&mut self, k: usize) {
        self.chosen = Some(k);
        self.stale = true;
    }

    // ---- the camera

    /// The camera that has the whole map in view.
    fn whole(&self) -> Camera {
        let (a, f) = (self.lay.all, self.free);
        let z = (((f.w - 36.) / a.w).min((f.h - 36.) / a.h) as f64).clamp(0.004, 1.);
        self.with_middle(z, a.x + a.w / 2., a.y + a.h / 2., 0.5, 0.5)
    }

    /// The start: all of it, right away.
    fn home(&mut self) {
        self.camera = self.whole();
        self.all = Some(self.camera);
        self.motion = Motion::Rest;
    }

    pub fn fit(&mut self) {
        let to = self.whole();
        self.all = Some(to);
        self.fly(to);
    }

    /// Go to what's in front of the border, or to what's behind it: its upper left corner, and as much of it as reads well.
    pub fn side(&mut self, trusted: bool) {
        let mut boxes = self.shown.keys.iter().filter(|&&k| self.g.nodes[k].trusted == trusted).map(|&k| self.lay.at[k]);
        let Some(first) = boxes.next() else { return };
        let (b, f) = (boxes.fold(first, |a, b| a.join(&b)), self.free);
        let z = if self.outline() { 1. } else { ((f.w - 60.) / b.w).min((f.h - 70.) / b.h).clamp(0.6, 1.1) } as f64;
        // The border itself should be there to see, and some of what's on the other side of it.
        let left = if self.outline() || !trusted { 24. } else { (f.w * 0.36).min(f.w - b.w * z as f32 - 24.).max(70.) };
        let high = if trusted && self.outline() { 90. } else { 34. };
        self.fly(Camera { x: b.x as f64 - (f.x + left) as f64 / z, y: b.y as f64 - (f.y + high) as f64 / z, z });
    }

    /// The camera that has a point of the board at a part of the free space.
    fn with_middle(&self, z: f64, x: f32, y: f32, across: f32, down: f32) -> Camera {
        let f = self.free;
        Camera { x: x as f64 - (f.x + f.w * across) as f64 / z, y: y as f64 - (f.y + f.h * down) as f64 / z, z }
    }

    /// The time now, also if the last picture is long ago.
    fn time(&self) -> f64 {
        clock().max(self.last)
    }

    fn fly(&mut self, to: Camera) {
        if self.calm {
            self.camera = to;
            self.motion = Motion::Rest;
        } else {
            self.motion = Motion::Fly { from: self.camera, to, since: self.time(), long: 380. };
        }
    }

    /// Bring a node into view. `gently` means only if it isn't there yet.
    pub fn show(&mut self, k: usize, gently: bool) {
        if !self.shown.has(k) {
            return;
        }
        let (b, f, z) = (self.lay.at[k], self.free, self.camera.z);
        let (x, y) = (((b.x as f64 - self.camera.x) * z) as f32, ((b.y as f64 - self.camera.y) * z) as f32);
        let (w, h) = (b.w * z as f32, b.h * z as f32);
        let inside = x >= f.x + 6. && y >= f.y + 6. && x + w <= f.right() - 6. && y + h <= f.bottom() - 6.;
        if inside && (gently || z >= 0.6) {
            return;
        }
        let z = if gently { z } else if z < 0.6 { 1. } else { z };
        let to = if gently {
            // Just as far as needed.
            let by = |at: f32, long: f32, low: f32, high: f32| if at < low { at - low } else { (at + long - high).max(0.).min(at - low) };
            Camera {
                x: self.camera.x + by(x, w, f.x + 24., f.right() - 24.) as f64 / z,
                y: self.camera.y + by(y, h, f.y + 24., f.bottom() - 24.) as f64 / z,
                z,
            }
        } else {
            let across = if self.outline() { 0.5 } else { 0.4 };
            self.with_middle(z, b.x + b.w / 2., b.y + b.h / 2., across, 0.36)
        };
        self.fly(to);
    }

    pub fn zoom(&mut self, by: f64, x: f64, y: f64, slowly: bool) {
        let (now, speed) = match self.motion {
            Motion::Zoom { to, speed, .. } if slowly => (to, speed),
            _ => (self.camera.z, 0.),
        };
        let to = (now * by).clamp(self.least(), MOST);
        let over = (self.camera.x + x / self.camera.z, self.camera.y + y / self.camera.z);
        if slowly && !self.calm {
            if !matches!(self.motion, Motion::Zoom { .. }) {
                self.moved = self.time();
            }
            self.motion = Motion::Zoom { to, speed, at: (x, y), over };
        } else {
            self.camera = Camera { x: over.0 - x / to, y: over.1 - y / to, z: to };
            self.motion = Motion::Rest;
        }
        self.zoomed = self.time();
    }

    /// Zoom around the middle, for buttons and keys.
    pub fn zoom_step(&mut self, by: f64) {
        let f = self.free;
        self.zoom(by, (f.x + f.w / 2.) as f64, (f.y + f.h / 2.) as f64, true);
    }

    fn least(&self) -> f64 {
        let (a, f) = (self.lay.all, self.free);
        ((f.w / a.w).min(f.h / a.h) as f64 * 0.7).clamp(0.004, 0.5)
    }

    pub fn pan(&mut self, x: f64, y: f64) {
        self.camera.x += x / self.camera.z;
        self.camera.y += y / self.camera.z;
        self.motion = Motion::Rest;
        self.hold();
    }

    /// Something of the board always stays on the screen.
    fn hold(&mut self) {
        let (a, f, z) = (self.lay.all, self.free, self.camera.z);
        let part = |low: f32, high: f32, from: f32, to: f32| {
            let keep = 70f64.min((high - low) as f64 * z / 2.);
            (low as f64 - (to as f64 - keep) / z, high as f64 - (from as f64 + keep) / z)
        };
        let (x, y) = (part(a.x, a.right(), f.x, f.right()), part(a.y, a.bottom(), f.y, f.bottom()));
        self.camera.x = self.camera.x.clamp(x.0, x.1.max(x.0));
        self.camera.y = self.camera.y.clamp(y.0, y.1.max(y.0));
    }

    // ---- fingers and mouse

    fn hit(&self, x: f64, y: f64) -> Option<Hit> {
        let z = self.camera.z;
        let (x, y) = ((self.camera.x + x / z) as f32, (self.camera.y + y / z) as f32);
        let by = if self.touch { 5. } else { 1. };
        let node = self.shown.keys.iter().copied().find(|&k| self.lay.at[k].has(x, y, by));
        if let Some(k) = node {
            let (b, cut) = (self.lay.at[k], self.labels[k].cut);
            // Too small to aim at a number, so it's the node.
            if z > 0.3 {
                if cut[UP] > 0. && x < b.x + cut[UP] {
                    return Some(Hit::Number(UP, k));
                }
                if cut[DOWN] > 0. && x > b.right() - cut[DOWN] {
                    return Some(Hit::Number(DOWN, k));
                }
            }
            return Some(Hit::Node(k));
        }
        self.lay.more.iter().position(|b| b.has(x, y, by)).map(Hit::More)
    }

    pub fn press(&mut self, id: i32, x: f64, y: f64, now: f64) {
        self.last = now;
        self.fingers.retain(|f| f.id != id);
        if self.fingers.is_empty() {
            self.dragged = false;
            self.trail.clear();
        } else {
            self.dragged = true;
        }
        self.fingers.push(Finger { id, x, y });
        self.motion = Motion::Rest;
    }

    /// Says whether there's something new to draw.
    pub fn moved(&mut self, id: i32, x: f64, y: f64, now: f64) -> bool {
        self.last = now;
        let Some(i) = self.fingers.iter().position(|f| f.id == id) else {
            // A mouse that's only passing by.
            let hit = self.hit(x, y);
            if hit == self.over {
                return false;
            }
            self.over = hit;
            self.stale = true;
            self.news.push(match hit {
                None => News::Nothing,
                Some(Hit::Node(k)) => News::Over(k, 0),
                Some(Hit::Number(dir, k)) => News::Over(k, 1 + dir as u32),
                Some(Hit::More(m)) => News::Over(self.shown.more[m].1, 3),
            });
            return true;
        };
        let (old_x, old_y) = (self.fingers[i].x, self.fingers[i].y);
        if !self.dragged {
            let far = (x - old_x).hypot(y - old_y);
            if far < if self.touch { 9. } else { 5. } {
                return false;
            }
            self.dragged = true;
            self.over = None;
            self.stale = true;
        }
        if self.fingers.len() == 2 {
            // Two fingers: what was between them stays between them.
            let o = &self.fingers[1 - i];
            let (before, after) = ((old_x - o.x).hypot(old_y - o.y).max(20.), (x - o.x).hypot(y - o.y).max(20.));
            let (mx, my) = ((old_x + o.x) / 2., (old_y + o.y) / 2.);
            self.zoom(after / before, mx, my, false);
            self.pan(-(x - old_x) / 2., -(y - old_y) / 2.);
        } else if self.fingers.len() == 1 {
            self.pan(old_x - x, old_y - y);
            self.trail.push((x, y, now));
            self.trail.retain(|t| now - t.2 < 90.);
        }
        (self.fingers[i].x, self.fingers[i].y) = (x, y);
        true
    }

    pub fn release(&mut self, id: i32, now: f64, cancelled: bool) {
        self.last = now;
        let Some(i) = self.fingers.iter().position(|f| f.id == id) else { return };
        let f = self.fingers.remove(i);
        if !self.fingers.is_empty() || cancelled {
            self.trail.clear();
            return;
        }
        if self.dragged {
            // A finger throws the board. A mouse puts it down, and then it stays there.
            if let (true, Some(a), Some(b)) = (self.touch, self.trail.first(), self.trail.last())
                && now - b.2 < 50.
                && b.2 > a.2
                && !self.calm
            {
                let (x, y) = ((a.0 - b.0) / (b.2 - a.2), (a.1 - b.1) / (b.2 - a.2));
                if x.hypot(y) > 0.15 {
                    self.moved = now;
                    self.motion = Motion::Glide { x, y };
                }
            }
            return;
        }
        match self.hit(f.x, f.y) {
            Some(Hit::Node(k)) => {
                self.choose(k);
                self.news.push(News::Open(k));
            }
            Some(Hit::Number(dir, k)) => self.fold(dir, k),
            Some(Hit::More(m)) => {
                let (dir, k, _) = self.shown.more[m];
                self.folds.more(dir, k);
                self.refresh(Some(k));
            }
            None => {
                if now - self.pressed < 320. {
                    self.zoom(2., f.x, f.y, true);
                    self.pressed = 0.;
                } else {
                    self.pressed = now;
                    self.news.push(News::Board);
                }
            }
        }
    }

    pub fn leave(&mut self) {
        if self.over.take().is_some() {
            self.stale = true;
            self.news.push(News::Nothing);
        }
    }

    fn fold(&mut self, dir: usize, k: usize) {
        if let (UP, Some(bit)) = (dir, self.g.bit(k)) {
            self.filter(if self.folds.mask == bit { 0 } else { bit });
            self.choose(k);
            self.show(k, true);
            self.news.push(News::Fold(k, dir));
            return;
        }
        self.folds.fold(&self.g, &self.shown, dir, k);
        self.refresh(Some(k));
        self.news.push(News::Fold(k, dir));
        if dir == DOWN && self.folds.open[DOWN][k] && !self.outline() {
            // Move over if what came up is past the right edge.
            let right = self.g.nodes[k].next[DOWN].iter().filter(|j| self.shown.has(j.0)).map(|j| self.lay.at[j.0].right()).fold(0., f32::max);
            let (z, f) = (self.camera.z, self.free);
            let past = (right as f64 - self.camera.x) * z - (f.right() - 20.) as f64;
            let room = (self.lay.at[k].x as f64 - self.camera.x) * z - (f.x + 20.) as f64;
            if past > 0. && room > 0. {
                self.fly(Camera { x: self.camera.x + past.min(room) / z, ..self.camera });
            }
        }
    }

    // ---- the keyboard

    /// 1 to 4 are left, right, up and down, 5 opens, 6 folds, 7 folds upwards, 8 goes to the first node.
    pub fn key(&mut self, key: u32, now: f64) {
        self.last = now;
        let Some(k) = self.chosen.filter(|&k| self.shown.has(k)) else {
            if let Some(&k) = self.shown.keys.first() {
                self.step_to(k);
            }
            return;
        };
        let at = |k: usize| self.lay.at[k];
        let next = |dir: usize| self.g.nodes[k].next[dir].iter().map(|j| j.0).filter(|&j| self.shown.has(j));
        let to = match key {
            1 => self.lay.lead[k].or_else(|| next(UP).next()),
            2 => {
                let first = next(DOWN).find(|&j| self.lay.lead[j] == Some(k)).or_else(|| next(DOWN).next());
                if !self.folds.open[DOWN][k] && !self.g.nodes[k].next[DOWN].is_empty() {
                    self.fold(DOWN, k);
                    self.show(k, true);
                    return;
                }
                first
            }
            3 | 4 => {
                let up = key == 3;
                let same = |&j: &usize| self.lay.outline || self.lay.rank[j] == self.lay.rank[k];
                let past = |&j: &usize| if up { at(j).y < at(k).y } else { at(j).y > at(k).y };
                let far = |j: &usize| (at(*j).y - at(k).y).abs();
                self.shown.keys.iter().copied().filter(same).filter(past).min_by(|a, b| far(a).total_cmp(&far(b)))
            }
            5 => {
                self.news.push(News::Open(k));
                None
            }
            6 | 7 => {
                let dir = if key == 6 { DOWN } else { UP };
                if !self.g.nodes[k].next[dir].is_empty() {
                    self.fold(dir, k);
                }
                None
            }
            8 => self.shown.keys.first().copied(),
            _ => None,
        };
        if let Some(j) = to {
            self.step_to(j);
        }
    }

    fn step_to(&mut self, k: usize) {
        self.choose(k);
        self.show(k, true);
        self.news.push(News::Move(k));
    }

    /// For reading out: how many nodes are hidden in a direction, and whether it's unfolded.
    pub fn about(&self, dir: usize, k: usize) -> i32 {
        if k >= self.g.nodes.len() || self.g.nodes[k].next[dir].is_empty() {
            return -2;
        }
        if self.folds.is_open(&self.shown, dir, k) { -1 } else { self.shown.hidden(&self.g, dir, k) as i32 }
    }

    // ---- one picture

    fn step(&mut self, now: f64) {
        let gone = (now - self.moved).clamp(0., 50.);
        self.moved = self.moved.max(now);
        self.last = self.last.max(now);
        match self.motion {
            Motion::Rest => {}
            Motion::Fly { from, to, since, long } => {
                let t = ease((now - since) / long);
                let z = from.z * (to.z / from.z).powf(t);
                // The middle of the screen goes straight from one place to the other.
                let (w, h) = (self.screen.0 / 2., self.screen.1 / 2.);
                let s = if (to.z / from.z - 1.).abs() < 1e-6 { t } else { (1. / from.z - 1. / z) / (1. / from.z - 1. / to.z) };
                let x = (from.x + w / from.z) * (1. - s) + (to.x + w / to.z) * s;
                let y = (from.y + h / from.z) * (1. - s) + (to.y + h / to.z) * s;
                self.camera = Camera { x: x - w / z, y: y - h / z, z };
                if now - since >= long {
                    self.camera = to;
                    self.motion = Motion::Rest;
                }
                if from.z != to.z {
                    self.zoomed = now;
                }
            }
            Motion::Zoom { to, speed, at, over } => {
                // A spring that never swings past its end, worked out exactly for however long the last picture took.
                let left = (self.camera.z / to).ln();
                let pull = speed + SPRING * left;
                let fades = (-SPRING * gone).exp();
                let (left, speed) = ((left + pull * gone) * fades, (speed - SPRING * pull * gone) * fades);
                let mut z = to * left.exp();
                self.motion = Motion::Zoom { to, speed, at, over };
                if left.abs() < 0.0008 && speed.abs() < 0.0001 {
                    z = to;
                    self.motion = Motion::Rest;
                }
                self.camera = Camera { x: over.0 - at.0 / z, y: over.1 - at.1 / z, z };
                self.zoomed = now;
            }
            Motion::Glide { x, y } => {
                let slower = (-gone / 260.).exp();
                self.pan(x * gone, y * gone);
                let (x, y) = (x * slower, y * slower);
                self.motion = if x.hypot(y) < 0.02 { Motion::Rest } else { Motion::Glide { x, y } };
            }
        }
        // Zooming into an empty spot, or folding what's in view, may not lose the board either.
        self.hold();
        if let Some((_, since)) = &self.slide
            && now - since >= FOLD
        {
            self.slide = None;
            self.marked = None;
        }
    }

    /// Draw a part of the board into lists, and give them the numbers of tile `i`. Without a spot, it's all that reaches into `region`, where it is right now.
    fn make(&mut self, new: &mut Vec<(usize, List)>, i: usize, spot: Option<Spot>, region: Box, level: Level) -> (f32, f32) {
        let tile = spot.and_then(|s| s.region());
        let origin = tile.map_or((0., 0.), |r| (r.x, r.y));
        let origin = if spot.is_none() { (region.x.round(), region.y.round()) } else { origin };
        let mut letters = std::mem::take(&mut self.letters);
        let place = |k| self.place(k);
        let scene = self.scene(&place, tile.unwrap_or(region), tile.is_some(), origin, level);
        let (mut lines, mut boxes, mut words) = (vec![], vec![], vec![]);
        scene.links(&mut lines);
        scene.note(&mut words, &mut letters, &self.note_lines);
        let note = Part { b: tile.unwrap_or(region), lines: 0, letters: words.len() / 4 };
        let parts = std::iter::once(note).chain(scene.boxes(&mut boxes, &mut words, &mut letters)).collect();
        self.letters = letters;
        if self.parts.len() <= i {
            self.parts.resize_with(i + 1, Vec::new);
        }
        self.parts[i] = parts;
        let first = 2 + 3 * i;
        new.extend([(first, List::Lines(lines)), (first + 1, List::Lines(boxes)), (first + 2, List::Letters(words))]);
        origin
    }

    fn scene<'a>(&'a self, at: &'a dyn Fn(usize) -> (Box, f32), region: Box, tile: bool, origin: (f32, f32), level: Level) -> Scene<'a> {
        Scene { g: &self.g, shore: self.shore(), shown: &self.shown, lay: &self.lay, labels: &self.labels, at, inks: self.inks, region, tile, origin, level }
    }

    fn make_tile(&mut self, new: &mut Vec<(usize, List)>, spot: Spot) {
        let i = self.tiles.add(spot) + 1;
        self.make(new, i, Some(spot), EVERYWHERE, spot.level);
    }

    pub fn picture(&mut self, now: f64) -> Picture {
        self.step(now);
        self.tiles.tick();
        let start = clock();
        let (z, ratio) = (self.camera.z, self.ratio);
        let pixels = z * ratio;
        let view = Box { x: self.camera.x as f32, y: self.camera.y as f32, w: (self.screen.0 / z) as f32, h: (self.screen.1 / z) as f32 };
        let level = Level::at(z as f32, pixels as f32);
        let sliding = self.slide.is_some();
        let mut new = vec![];

        // Which tiles make up this picture? Nothing means tile 0.
        let mut more = false;
        let tiles: Option<Vec<(usize, Spot)>> = if sliding {
            let region = view.grow(view.w * 0.02, view.h * 0.02);
            let origin = self.make(&mut new, 0, None, region, level);
            self.loose = Some((region, origin));
            self.level = level;
            None
        } else {
            let want = Spot::all(level, &view, &self.lay.all);
            for &s in &want {
                if clock() - start > NOW {
                    break;
                }
                if !self.tiles.has(s) {
                    self.make_tile(&mut new, s);
                }
            }
            let mut draw = Some(want.clone());
            if self.tiles.find(&want).is_none() {
                // Not all of them are there yet. The last level can stand in, or tile 0, or, while the zoom changes, spots of color.
                more = true;
                let last = Spot::all(self.level, &view, &self.lay.all);
                let far = Spot::all(Level::far(), &view, &self.lay.all);
                if self.tiles.find(&last).is_some() {
                    draw = Some(last);
                } else if self.loose.as_ref().is_some_and(|l| l.0.covers(&view)) {
                    draw = None;
                } else if matches!(self.motion, Motion::Fly { .. } | Motion::Zoom { .. }) {
                    if !self.tiles.has(far[0]) {
                        self.make_tile(&mut new, far[0]);
                    }
                    draw = Some(far);
                } else {
                    for &s in &want {
                        if !self.tiles.has(s) {
                            self.make_tile(&mut new, s);
                        }
                    }
                    self.level = level;
                }
            } else {
                self.level = level;
                // With time to spare, make what's just outside, and what you'd see if you zoomed.
                let (out, closer) = level.next(ratio as f32);
                let around = view.grow(view.w * 0.5, view.h * 0.5);
                let ahead = Spot::all(level, &around, &self.lay.all).into_iter().chain(Spot::all(out, &view.grow(view.w, view.h), &self.lay.all));
                let ahead = ahead.chain(closer.into_iter().flat_map(|l| Spot::all(l, &view.grow(view.w * -0.25, view.h * -0.25), &self.lay.all)));
                let ahead: Vec<Spot> = ahead.chain(Spot::all(Level::far(), &view, &self.lay.all)).collect();
                for s in ahead {
                    if !self.tiles.has(s) {
                        if clock() - start > AHEAD {
                            more = true;
                            break;
                        }
                        self.make_tile(&mut new, s);
                    }
                }
            }
            draw.and_then(|d| self.tiles.find(&d).map(|found| found.into_iter().zip(d).collect()))
        };

        // The board moves by whole pixels, so that it looks the same everywhere. Not while the zoom changes, because then it would shake.
        let moves = !matches!(self.motion, Motion::Rest | Motion::Glide { .. });
        let still = !moves && now - self.zoomed > 120.;
        let whole = |v: f64| if still { v.round() } else { v };
        let camera = (whole(self.camera.x * pixels), whole(self.camera.y * pixels));
        let put = |o: (f32, f32)| ((o.0 as f64 * pixels - camera.0) as f32, (o.1 as f64 * pixels - camera.1) as f32);
        let tiles: Vec<(usize, (f32, f32))> = match tiles {
            Some(tiles) => tiles.into_iter().map(|(i, s)| (i + 1, s.region().map_or((0., 0.), |r| (r.x, r.y)))).collect(),
            None => self.loose.iter().map(|l| (0, l.1)).collect(),
        };
        let mut boxes = 0;
        let draw: Vec<Draw> = tiles.into_iter().map(|(i, o)| self.inside(i, put(o), &view, &mut boxes)).collect();

        let far = level.detail == 0;
        let good = self.marked.as_ref().is_some_and(|m| m.region.covers(&view) && !sliding && m.far == far && (0.6..1.7).contains(&(z / m.zoom)));
        if !good {
            let by = if sliding { 0.02 } else { 0.5 };
            self.marked = Some(Marked { region: view.grow(view.w * by, view.h * by), origin: (view.x.round(), view.y.round()), zoom: z, far });
        }
        let stale = std::mem::take(&mut self.stale);
        if !good || stale {
            self.mark(&mut new, level, !good);
        }
        let marks = self.marked.as_ref().map_or((0., 0.), |m| put(m.origin));

        let faint = std::array::from_fn(|i| if i < 3 { self.inks.line[i] as f32 / 255. } else { faint(z as f32, ratio as f32) });
        // Would this picture be the same as the last one?
        let last = (draw, [pixels as f32, marks.0, marks.1, still as u32 as f32]);
        let paint = !good || stale || sliding || last != self.last_draw;
        let draw = last.0.clone();
        self.last_draw = last;
        let across = self.lay.outline;
        let shore = (self.shore().map_or(f32::NAN, |v| if across { put((0., v)).1 } else { put((v, 0.)).0 }), across);
        Picture { paint, again: more || sliding || !still || !matches!(self.motion, Motion::Rest), new, draw, boxes, marks, shore, scale: pixels as f32, still, faint }
    }

    /// What to draw of a tile: only the boxes that reach into the window.
    fn inside(&self, i: usize, (x, y): (f32, f32), view: &Box, count: &mut usize) -> Draw {
        let mut d = Draw { tile: i, x, y, ..Draw::default() };
        let (mut line, mut letter) = (0, 0);
        // Boxes that follow each other in the lists get drawn together.
        let add = |to: &mut Vec<(usize, usize)>, from: usize, end: usize| match to.last_mut() {
            Some(l) if l.0 + l.1 == from => l.1 += end - from,
            _ if end > from => to.push((from, end - from)),
            _ => {}
        };
        for (n, p) in self.parts.get(i).into_iter().flatten().enumerate() {
            if p.b.meets(view) {
                add(&mut d.boxes, line, p.lines);
                add(&mut d.letters, letter, p.letters);
                // The first one is the note.
                *count += (n > 0) as usize;
            }
            (line, letter) = (p.lines, p.letters);
        }
        d
    }

    /// How many boxes are unfolded.
    pub fn unfolded(&self) -> usize {
        self.shown.keys.len() + self.shown.more.len()
    }

    /// The faint links, and the links of the node that's selected and the one that's under the mouse.
    fn mark(&self, new: &mut Vec<(usize, List)>, level: Level, all: bool) {
        let Some(m) = &self.marked else { return };
        let place = |k| self.place(k);
        let scene = self.scene(&place, m.region, false, m.origin, level);
        if all {
            let mut faint = vec![];
            scene.faint(&mut faint);
            new.push((0, List::Faint(faint)));
        }
        let mut marks = vec![];
        scene.shore(&mut marks, m.zoom as f32);
        let over = match self.over {
            Some(Hit::Node(k) | Hit::Number(_, k)) => Some(k),
            _ => None,
        };
        let zoom = m.zoom as f32;
        let wide = |w: f32| w.max(w / 2. / zoom);
        if let Some(k) = over.filter(|&k| Some(k) != self.chosen) {
            scene.marks(&mut marks, k, self.inks.soft, wide(2.6));
        }
        if let Some(k) = self.chosen.filter(|&k| self.shown.has(k)) {
            scene.marks(&mut marks, k, self.inks.red, wide(3.));
            scene.ring(&mut marks, k, zoom);
        }
        new.push((1, List::Lines(marks)));
    }
}
