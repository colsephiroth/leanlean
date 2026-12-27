//! The map as an app: what's selected, where the camera is, and what fingers, mouse and keys do.

use crate::board::{detail, faint, label, readable, Inks, Label, Scene};
use crate::graph::{Folds, Graph, Shown, DOWN, UP};
use crate::layout::{layout, width, Box, Layout, MANY};
use crate::pen::Seg;
use crate::text::{Letter, Type, LINE, NOTE};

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

#[derive(Clone, Copy, Default)]
struct Camera {
    x: f64,
    y: f64,
    z: f64,
}

#[derive(Clone, Copy)]
enum Motion {
    Rest,
    Fly { from: Camera, to: Camera, since: f64, long: f64 },
    /// Zoom towards a point that stays where it is on the screen.
    Zoom { to: f64, at: (f64, f64), over: (f64, f64) },
    Glide { x: f64, y: f64 },
}

struct Finger {
    id: i32,
    x: f64,
    y: f64,
}

/// What's in the lists for the graphics chip.
struct Built {
    region: Box,
    origin: (f64, f64),
    zoom: f64,
    detail: u8,
    letters: f32,
}

#[derive(Default)]
pub struct Lists {
    pub faint: Vec<[f32; 4]>,
    pub links: Vec<Seg>,
    pub marks: Vec<Seg>,
    pub boxes: Vec<Seg>,
    pub letters: Vec<Letter>,
}

/// What one picture needs: which lists are new, and how to place them.
pub struct Picture {
    pub fresh: bool,
    pub fresh_marks: bool,
    pub scale: f32,
    pub x: f32,
    pub y: f32,
    pub letters: f32,
    /// The color of the faint links.
    pub faint: [f32; 4],
    pub again: bool,
}

const FOLD: f64 = 240.;
const MOST: f64 = 3.;
/// With more nodes than this, nothing slides when something gets folded.
const STILL: usize = 700;

pub struct App {
    g: Graph,
    start: Vec<usize>,
    note: Vec<String>,
    note_lines: Vec<(String, f32, f32)>,
    pub folds: Folds,
    shown: Shown,
    lay: Layout,
    labels: Vec<Label>,
    letters: Type,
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
    zoomed: f64,
    chosen: Option<usize>,
    over: Option<Hit>,
    /// Where the nodes slide from, and since when.
    slide: Option<(Vec<Option<(f32, f32)>>, f64)>,
    built: Option<Built>,
    marked: bool,
    pub lists: Lists,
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
            zoomed: 0.,
            chosen: None,
            over: None,
            slide: None,
            built: None,
            marked: false,
            lists: Lists::default(),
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
        self.shown = self.folds.shown(&self.g);
        let outline = self.outline();
        let w = width(outline, self.screen.0 as f32);
        for i in 0..self.shown.keys.len() {
            let k = self.shown.keys[i];
            let numbers = [DOWN, UP].map(|dir| self.number(dir, k));
            self.labels[k] = label(&mut self.letters, &self.g, k, w, self.touch, numbers);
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
        self.slide = moves.then_some((from, self.last));
        self.built = None;
        self.over = None;
    }

    /// A narrow screen gets an outline, but not for a crowd: that would be a mile long.
    fn outline(&self) -> bool {
        self.screen.0 < 700. && self.shown.keys.len() <= MANY
    }

    fn number(&self, dir: usize, k: usize) -> String {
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

    /// The note goes under the first node, where nothing else ever is, or above it on a narrow screen.
    fn write_note(&mut self) {
        self.note_lines.clear();
        let Some(&top) = self.lay.tops.last() else { return };
        if self.lay.tops[0] != 0 {
            return;
        }
        let high = LINE[NOTE as usize];
        let room = width(self.outline(), self.screen.0 as f32) + if self.outline() { 50. } else { 6. };
        let mut y = 0.;
        for part in &self.note {
            for line in self.letters.wrap(NOTE, part, room) {
                self.note_lines.push((line, 0., y));
                y += high;
            }
            y += 9.;
        }
        let down = if self.outline() { self.lay.all.y - y - 2. + high * 0.75 } else { self.lay.at[top].bottom() + 36. + high * 0.75 };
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

    // ---- what the page asks for

    pub fn resize(&mut self, w: f64, h: f64, ratio: f64, free: Box, touch: bool, calm: bool) {
        let first = self.screen.0 < 1.;
        let changed = (w, touch) != (self.screen.0, self.touch);
        self.built = if self.ratio != ratio || h != self.screen.1 { None } else { self.built.take() };
        (self.screen, self.ratio, self.free, self.touch, self.calm) = ((w, h), ratio, free, touch, calm);
        if first || changed {
            self.shown = Shown::default();
            self.refresh(None);
        }
        if first {
            self.home();
        } else if changed && self.chosen.is_some() {
            self.show(self.chosen.unwrap_or(0), true);
        }
    }

    /// The fonts or the colors are new.
    pub fn again(&mut self) {
        self.letters = Type::default();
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
        self.marked = false;
    }

    // ---- the camera

    /// The start: from the top left, and never smaller than it reads well. What doesn't fit goes on past the edge.
    fn home(&mut self) {
        let (a, f) = (self.lay.all, self.free);
        let z = if self.outline() { 1. } else { ((f.w - 40.) / a.w).clamp(0.8, 1.2) } as f64;
        // In the middle if there's room, and from the edge if there isn't.
        let spare = |room: f32, long: f32| ((room as f64 / z - long as f64) / 2.).clamp(18. / z, 90.);
        let (x, y) = (a.x as f64 - spare(f.w, a.w) - f.x as f64 / z, a.y as f64 - spare(f.h, a.h).min(46.) - f.y as f64 / z);
        self.camera = Camera { x, y, z };
        self.motion = Motion::Rest;
    }

    pub fn fit(&mut self) {
        let (a, f) = (self.lay.all, self.free);
        let z = (((f.w - 36.) / a.w).min((f.h - 36.) / a.h) as f64).clamp(0.004, 1.);
        let to = self.with_middle(z, a.x + a.w / 2., a.y + a.h / 2., 0.5, 0.5);
        self.fly(to);
    }

    /// The camera that has a point of the board at a part of the free space.
    fn with_middle(&self, z: f64, x: f32, y: f32, across: f32, down: f32) -> Camera {
        let f = self.free;
        Camera { x: x as f64 - (f.x + f.w * across) as f64 / z, y: y as f64 - (f.y + f.h * down) as f64 / z, z }
    }

    fn fly(&mut self, to: Camera) {
        if self.calm {
            self.camera = to;
            self.motion = Motion::Rest;
        } else {
            self.motion = Motion::Fly { from: self.camera, to, since: self.last, long: 380. };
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
        let now = match self.motion {
            Motion::Zoom { to, .. } if slowly => to,
            _ => self.camera.z,
        };
        let to = (now * by).clamp(self.least(), MOST);
        let over = (self.camera.x + x / self.camera.z, self.camera.y + y / self.camera.z);
        if slowly && !self.calm {
            self.motion = Motion::Zoom { to, at: (x, y), over };
        } else {
            self.camera = Camera { x: over.0 - x / to, y: over.1 - y / to, z: to };
            self.motion = Motion::Rest;
        }
        self.zoomed = self.last;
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
            self.marked = false;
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
            self.marked = false;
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
            if let (Some(a), Some(b)) = (self.trail.first(), self.trail.last())
                && now - b.2 < 50.
                && b.2 > a.2
                && !self.calm
            {
                let (x, y) = ((a.0 - b.0) / (b.2 - a.2), (a.1 - b.1) / (b.2 - a.2));
                if x.hypot(y) > 0.15 {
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
            self.marked = false;
            self.news.push(News::Nothing);
        }
    }

    fn fold(&mut self, dir: usize, k: usize) {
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
        let gone = (now - self.last).clamp(0., 50.);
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
            Motion::Zoom { to, at, over } => {
                let part = 1. - (-gone / 70.).exp();
                let mut z = self.camera.z * (to / self.camera.z).powf(part);
                if (z / to - 1.).abs() < 0.002 {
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
        if let Some((_, since)) = &self.slide
            && now - since >= FOLD
        {
            self.slide = None;
            self.built = None;
        }
    }

    pub fn picture(&mut self, now: f64) -> Picture {
        self.step(now);
        let (z, ratio) = (self.camera.z, self.ratio);
        let pixels = z * ratio;

        // A new sheet of letters, once the zoom has come to rest or the letters look wrong.
        let settled = matches!(self.motion, Motion::Rest | Motion::Glide { .. }) && now - self.zoomed > 120.;
        let want = (pixels as f32).min(self.letters.most());
        let have = self.letters.scale;
        let reads = readable(23., pixels as f32);
        if reads && (have == 0. || settled && have != want || !(0.5..1.9).contains(&(want / have))) {
            self.letters.draw_sheet(want);
        }

        let view = Box { x: self.camera.x as f32, y: self.camera.y as f32, w: (self.screen.0 / z) as f32, h: (self.screen.1 / z) as f32 };
        let sliding = self.slide.is_some();
        let good = self.built.as_ref().is_some_and(|b| {
            let r = b.region;
            let whole = r.x <= view.x && r.y <= view.y && r.right() >= view.right() && r.bottom() >= view.bottom();
            whole && !sliding && b.detail == detail(z as f32) && (0.6..1.7).contains(&(z / b.zoom)) && b.letters == self.letters.scale
        });
        if !good {
            let by = if sliding { 0.02 } else { 0.5 };
            self.built = Some(Built {
                region: view.grow(view.w * by, view.h * by),
                origin: ((self.camera.x).round(), (self.camera.y).round()),
                zoom: z,
                detail: detail(z as f32),
                letters: self.letters.scale,
            });
        }
        let marks = !good || !self.marked;
        if marks {
            self.build(!good);
        }
        let (ox, oy) = self.built.as_ref().map_or((0., 0.), |b| b.origin);
        Picture {
            fresh: !good,
            fresh_marks: marks,
            scale: pixels as f32,
            x: ((ox - self.camera.x) * pixels).round() as f32,
            y: ((oy - self.camera.y) * pixels).round() as f32,
            letters: if self.letters.scale > 0. { pixels as f32 / self.letters.scale } else { 0. },
            faint: std::array::from_fn(|i| if i < 3 { self.inks.line[i] as f32 / 255. } else { faint(z as f32, ratio as f32) }),
            again: !matches!(self.motion, Motion::Rest) || sliding || reads && self.letters.scale != want,
        }
    }

    fn build(&mut self, all: bool) {
        let Some(b) = &self.built else { return };
        let mut lists = std::mem::take(&mut self.lists);
        let mut letters = std::mem::take(&mut self.letters);
        let scene = Scene {
            g: &self.g,
            shown: &self.shown,
            lay: &self.lay,
            labels: &self.labels,
            at: &|k| self.place(k),
            inks: self.inks,
            region: b.region,
            origin: (b.origin.0 as f32, b.origin.1 as f32),
            zoom: b.zoom as f32,
            pixels: (b.zoom * self.ratio) as f32,
        };
        if all {
            lists.links.clear();
            lists.faint.clear();
            lists.boxes.clear();
            lists.letters.clear();
            scene.links(&mut lists.links, &mut lists.faint);
            scene.note(&mut lists.letters, &mut letters, &self.note_lines);
            scene.boxes(&mut lists.boxes, &mut lists.letters, &mut letters);
        }
        lists.marks.clear();
        let over = match self.over {
            Some(Hit::Node(k) | Hit::Number(_, k)) => Some(k),
            _ => None,
        };
        let wide = |w: f32| w.max(w / 2. / scene.zoom);
        if let Some(k) = over.filter(|&k| Some(k) != self.chosen) {
            scene.marks(&mut lists.marks, k, self.inks.soft, wide(2.6));
        }
        if let Some(k) = self.chosen.filter(|&k| self.shown.has(k)) {
            scene.marks(&mut lists.marks, k, self.inks.red, wide(3.));
            scene.ring(&mut lists.marks, k);
        }
        self.marked = true;
        self.lists = lists;
        self.letters = letters;
    }
}
