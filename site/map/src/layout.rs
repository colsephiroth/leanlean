//! Where everything goes. On a wide screen each step down is a column to the right, on a narrow one it's an outline.

use crate::graph::{Graph, Shown, DOWN};

pub const WIDE: f32 = 204.;
const COLUMN: f32 = 258.;
const GAP: f32 = 13.;
/// How high the boxes "12 more under …" are.
const MORE: f32 = 46.;
/// The border between what's proved and what's trusted takes this much more room than two columns have between them.
const SHORE: f32 = 96.;
/// And on a narrow screen, where it lies across.
const SHORE_ACROSS: f32 = 84.;
/// More nodes than this, and the columns close up, so that the board stays about as wide as it's high.
pub const MANY: usize = 420;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Box {
    pub x: f32,
    pub y: f32,
    pub w: f32,
    pub h: f32,
}

impl Box {
    pub fn right(&self) -> f32 {
        self.x + self.w
    }
    pub fn bottom(&self) -> f32 {
        self.y + self.h
    }
    pub fn has(&self, x: f32, y: f32, by: f32) -> bool {
        x > self.x - by && x < self.right() + by && y > self.y - by && y < self.bottom() + by
    }
    pub fn meets(&self, o: &Box) -> bool {
        self.x < o.right() && o.x < self.right() && self.y < o.bottom() && o.y < self.bottom()
    }
    /// Its left and upper edges belong to it, and the other two don't.
    pub fn holds(&self, x: f32, y: f32) -> bool {
        x >= self.x && x < self.right() && y >= self.y && y < self.bottom()
    }
    pub fn covers(&self, o: &Box) -> bool {
        self.x <= o.x && self.y <= o.y && self.right() >= o.right() && self.bottom() >= o.bottom()
    }
    pub fn grow(&self, x: f32, y: f32) -> Box {
        Box { x: self.x - x, y: self.y - y, w: self.w + 2. * x, h: self.h + 2. * y }
    }
    pub fn join(&self, o: &Box) -> Box {
        let (x, y) = (self.x.min(o.x), self.y.min(o.y));
        Box { x, y, w: self.right().max(o.right()) - x, h: self.bottom().max(o.bottom()) - y }
    }
}

#[derive(Default)]
pub struct Layout {
    pub outline: bool,
    /// For each node of the graph, also those that don't show.
    pub at: Vec<Box>,
    pub rank: Vec<u32>,
    /// The node that it hangs from.
    pub lead: Vec<Option<usize>>,
    /// The boxes "12 more under …", in the order of `Shown::more`.
    pub more: Vec<Box>,
    pub all: Box,
    pub tops: Vec<usize>,
    /// The border: how far to the right it is, or how far down in an outline. What's trusted is behind it, and everything else is in front of it.
    pub shore: Option<f32>,
}

pub fn width(outline: bool, screen: f32) -> f32 {
    if outline { (screen - 132.).clamp(190., 300.) } else { WIDE }
}

pub fn layout(g: &Graph, s: &Shown, outline: bool, screen: f32, height: &dyn Fn(usize) -> f32) -> Layout {
    let n = g.nodes.len();
    let mut l = Layout { outline, at: vec![Box::default(); n], rank: vec![0; n], lead: vec![None; n], ..Layout::default() };

    // The rank is the longest way down from the top.
    let (mut waits, mut out) = (vec![0; n], vec![vec![]; n]);
    // A link over the border says nothing about the rank: all that's trusted is further to the right than all the rest.
    let across = |e: usize| g.nodes[g.links[e].from].trusted != g.nodes[g.links[e].to].trusted;
    for &e in s.links.iter().filter(|&&e| !across(e)) {
        waits[g.links[e].to] += 1;
        out[g.links[e].from].push(g.links[e].to);
    }
    let mut todo: Vec<usize> = s.keys.iter().copied().filter(|&k| waits[k] == 0).collect();
    l.tops = todo.clone();
    let mut at = 0;
    while at < todo.len() {
        let k = todo[at];
        at += 1;
        for &j in &out[k] {
            if l.rank[k] + 1 > l.rank[j] {
                l.rank[j] = l.rank[k] + 1;
                l.lead[j] = Some(k);
            }
            waits[j] -= 1;
            if waits[j] == 0 {
                todo.push(j);
            }
        }
    }
    let trusted = |k: usize| g.nodes[k].trusted;
    let any = s.keys.iter().any(|&k| trusted(k)) && s.keys.iter().any(|&k| !trusted(k));
    let after = if any { s.keys.iter().filter(|&&k| !trusted(k)).map(|&k| l.rank[k] + 1).max().unwrap_or(0) } else { 0 };
    // A box "12 more under …" takes a column, too.
    let after = s.more.iter().filter(|m| any && !trusted(m.1)).map(|m| l.rank[m.1] + 2).fold(after, u32::max);
    if !outline {
        for &k in s.keys.iter().filter(|&&k| trusted(k)) {
            l.rank[k] += after;
        }
    }
    l.tops.sort_by_key(|&k| trusted(k));
    let mut tree: Vec<Vec<usize>> = vec![vec![]; n];
    for &k in &s.keys {
        for &(j, _) in &g.nodes[k].next[DOWN] {
            if s.has(j) && l.lead[j] == Some(k) && trusted(j) == trusted(k) {
                tree[k].push(j);
            }
        }
    }
    let mut extra: Vec<Vec<usize>> = vec![vec![]; n];
    for (i, m) in s.more.iter().enumerate() {
        extra[m.1].push(i);
    }

    let (w, step) = if outline { (width(true, screen), 26.) } else { (WIDE, COLUMN) };
    l.more = vec![Box::default(); s.more.len()];
    if !outline && s.keys.len() > MANY {
        columns(g, s, &mut l, height);
    } else {
        struct Put<'a> {
            l: &'a mut Layout,
            tree: &'a [Vec<usize>],
            extra: &'a [Vec<usize>],
            height: &'a dyn Fn(usize) -> f32,
            w: f32,
            step: f32,
        }
        impl Put<'_> {
            /// Puts a node and what hangs from it, and says where the next one can go.
            fn put(&mut self, k: usize, y: f32) -> f32 {
                let (x, h) = (self.l.rank[k] as f32 * self.step, (self.height)(k));
                self.l.at[k] = Box { x, y, w: self.w, h };
                let own = y + h + GAP;
                let mut z = if self.l.outline { own } else { y };
                for &c in &self.tree[k] {
                    z = self.put(c, z);
                }
                for &m in &self.extra[k] {
                    self.l.more[m] = Box { x: x + self.step, y: z, w: self.w, h: MORE };
                    z += MORE + GAP;
                }
                z.max(own)
            }
        }
        let tops = l.tops.clone();
        let first = tops.iter().position(|&k| trusted(k));
        let mut p = Put { l: &mut l, tree: &tree, extra: &extra, height, w, step };
        let mut y = 0.;
        for (i, &k) in tops.iter().enumerate() {
            if any && first == Some(i) {
                // On a wide screen, the trusted side has columns of its own, and starts at the top.
                y = if outline { y + SHORE_ACROSS } else { 0. };
                p.l.shore = outline.then_some(y - SHORE_ACROSS / 2. - GAP / 2.);
            }
            y = p.put(k, if i > 0 && first != Some(i) { y + 12. } else { y });
        }
    }
    if any && !outline {
        for b in s.keys.iter().filter(|&&k| trusted(k)).map(|&k| k as isize).chain((0..s.more.len()).filter(|&i| trusted(s.more[i].1)).map(|i| -1 - i as isize)) {
            if b >= 0 { l.at[b as usize].x += SHORE } else { l.more[(-1 - b) as usize].x += SHORE }
        }
        l.shore = Some(after as f32 * COLUMN - (COLUMN - WIDE) / 2. + SHORE / 2.);
    }
    let mut boxes = s.keys.iter().map(|&k| l.at[k]).chain(l.more.iter().copied());
    if let Some(first) = boxes.next() {
        l.all = boxes.fold(first, |a, b| a.join(&b));
    }
    l
}

/// For a crowd: each column is as short as it can be, with its nodes in the order of what they hang from, and next to it.
fn columns(g: &Graph, s: &Shown, l: &mut Layout, height: &dyn Fn(usize) -> f32) {
    enum One {
        Node(usize),
        More(usize),
    }
    let mut cols: Vec<Vec<One>> = vec![];
    let mut add = |r: usize, one: One| {
        if cols.len() <= r {
            cols.resize_with(r + 1, Vec::new);
        }
        cols[r].push(one);
    };
    for &k in &s.keys {
        add(l.rank[k] as usize, One::Node(k));
    }
    for (i, m) in s.more.iter().enumerate() {
        add(l.rank[m.1] as usize + 1, One::More(i));
    }
    // The middle of everything above a node.
    let mut sum = vec![(0f32, 0f32); g.nodes.len()];
    let mut out: Vec<Vec<usize>> = vec![vec![]; g.nodes.len()];
    for &e in &s.links {
        out[g.links[e].from].push(g.links[e].to);
    }
    for (r, col) in cols.into_iter().enumerate() {
        let middle = |b: Box| b.y + b.h / 2.;
        let mut col: Vec<(f32, f32, One)> = col
            .into_iter()
            .map(|one| match one {
                One::Node(k) => (if sum[k].1 > 0. { sum[k].0 / sum[k].1 } else { 0. }, height(k), one),
                One::More(m) => (middle(l.at[s.more[m].1]), MORE, one),
            })
            .collect();
        col.sort_by(|a, b| a.0.total_cmp(&b.0));
        let high: f32 = col.iter().map(|c| c.1 + GAP).sum();
        let mut y = col.iter().map(|c| c.0).sum::<f32>() / col.len() as f32 - high / 2.;
        for (_, h, one) in col {
            let b = Box { x: r as f32 * COLUMN, y, w: WIDE, h };
            y += h + GAP;
            match one {
                One::More(m) => l.more[m] = b,
                One::Node(k) => {
                    l.at[k] = b;
                    for &j in &out[k] {
                        sum[j].0 += middle(b);
                        sum[j].1 += 1.;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::{tests::sample, Folds};

    #[test]
    fn nothing_lies_on_anything_else() {
        let g = sample();
        for f in [Folds::start(&g, &[0, 1, 2, 3]), Folds::filter(&g, 7), Folds::all(&g)] {
            let s = f.shown(&g);
            for outline in [false, true] {
                let l = layout(&g, &s, outline, 390., &|k| 46. + (k % 3) as f32 * 17.);
                let boxes: Vec<Box> = s.keys.iter().map(|&k| l.at[k]).chain(l.more.iter().copied()).collect();
                for (i, a) in boxes.iter().enumerate() {
                    assert!(boxes[..i].iter().all(|b| !a.meets(b)));
                }
                // And every link goes to the right, or in.
                assert!(s.links.iter().all(|&e| (outline && g.nodes[g.links[e].to].trusted) || l.rank[g.links[e].from] < l.rank[g.links[e].to]));
                // What's trusted is behind the border, and nothing else is.
                let shore = l.shore.unwrap();
                for &k in &s.keys {
                    let (from, to) = if outline { (l.at[k].y, l.at[k].bottom()) } else { (l.at[k].x, l.at[k].right()) };
                    assert!(if g.nodes[k].trusted { from > shore + 20. } else { to < shore - 20. });
                }
            }
        }
    }
}
