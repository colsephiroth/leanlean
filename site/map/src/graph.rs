//! The graph, and which part of it is showing: what the starting nodes lead to, through every node that isn't folded.

pub const DOWN: usize = 0;
pub const UP: usize = 1;
/// How many neighbours a node shows at first.
const STEP: usize = 12;

#[derive(Default)]
pub struct Node {
    pub look: u8,
    pub idea: bool,
    /// An idea that's a part of LeanLean, and not only a name for others inside it.
    pub part: bool,
    /// Nobody has proved it, and the rest depends on it. These have a side of the board of their own.
    pub trusted: bool,
    /// The trusted ideas that it rests on, one bit each, in the order of `Graph::trusted`. A trusted node has its own bit.
    pub needs: u32,
    pub name: String,
    /// The small line under the name.
    pub small: String,
    /// What it's made of (DOWN) and what leads to it (UP): the other node and the number of the link.
    pub next: [Vec<(usize, usize)>; 2],
}

pub struct Link {
    pub from: usize,
    pub to: usize,
    pub by_hand: bool,
}

/// One row of bits for each node.
struct Bits {
    width: usize,
    bits: Vec<u64>,
}

impl Bits {
    fn new(n: usize) -> Bits {
        let width = n.div_ceil(64);
        Bits { width, bits: vec![0; width * n] }
    }
    fn row(&self, i: usize) -> &[u64] {
        &self.bits[i * self.width..(i + 1) * self.width]
    }
    fn has(&self, i: usize, j: usize) -> bool {
        self.row(i)[j / 64] >> (j % 64) & 1 == 1
    }
    fn join(&mut self, i: usize, j: usize) {
        for w in 0..self.width {
            let b = self.bits[j * self.width + w];
            self.bits[i * self.width + w] |= b;
        }
        self.bits[i * self.width + j / 64] |= 1 << (j % 64);
    }
}

pub struct Graph {
    pub nodes: Vec<Node>,
    pub links: Vec<Link>,
    /// The ideas on the trusted side. They always show.
    pub trusted: Vec<usize>,
    /// Everything that a node leads to, however far, in both directions.
    far: [Bits; 2],
}

impl Graph {
    pub fn new(mut nodes: Vec<Node>, links: Vec<Link>) -> Graph {
        for (e, l) in links.iter().enumerate() {
            nodes[l.from].next[DOWN].push((l.to, e));
            nodes[l.to].next[UP].push((l.from, e));
        }
        let n = nodes.len();
        let far = [DOWN, UP].map(|dir| {
            let mut bits = Bits::new(n);
            // Each node after everything that it leads to.
            let mut waits: Vec<usize> = nodes.iter().map(|x| x.next[dir].len()).collect();
            let mut todo: Vec<usize> = (0..n).filter(|&i| waits[i] == 0).collect();
            while let Some(i) = todo.pop() {
                for &(j, _) in &nodes[i].next[dir] {
                    bits.join(i, j);
                }
                for &(j, _) in &nodes[i].next[1 - dir] {
                    waits[j] -= 1;
                    if waits[j] == 0 {
                        todo.push(j);
                    }
                }
            }
            bits
        });
        let trusted = (0..n).filter(|&i| nodes[i].idea && nodes[i].trusted).collect();
        Graph { nodes, links, trusted, far }
    }

    /// Its bit in `Node::needs`, if it's one of the trusted ideas.
    pub fn bit(&self, k: usize) -> Option<u32> {
        self.trusted.iter().position(|&t| t == k).map(|i| 1 << i)
    }

    /// How many parts rest on some of the trusted ideas.
    pub fn resting(&self, mask: u32) -> usize {
        self.nodes.iter().filter(|x| x.part && !x.trusted && x.needs & mask != 0).count()
    }

    pub fn leads(&self, dir: usize, from: usize, to: usize) -> bool {
        self.far[dir].has(from, to)
    }
}

/// What's folded and what isn't.
#[derive(Clone, Default)]
pub struct Folds {
    pub anchors: Vec<usize>,
    pub open: [Vec<bool>; 2],
    limit: [Vec<usize>; 2],
    /// With a filter on: the ideas that may show.
    only: Option<Vec<bool>>,
    /// The filter: only what rests on one of these trusted ideas, one bit each. 0 is no filter.
    pub mask: u32,
}

/// What shows.
#[derive(Default)]
pub struct Shown {
    pub keys: Vec<usize>,
    bits: Vec<u64>,
    pub links: Vec<usize>,
    /// What rests on which trusted idea: a line over the border from everything that shows, unless something that it's unfolded into has the same line.
    pub trust: Vec<(usize, usize)>,
    /// The nodes with a link from above.
    led: Vec<bool>,
    /// "12 more under …": the direction, the node and how many.
    pub more: Vec<(usize, usize, usize)>,
}

impl Shown {
    pub fn has(&self, i: usize) -> bool {
        self.bits.get(i / 64).is_some_and(|b| b >> (i % 64) & 1 == 1)
    }
    fn add(&mut self, i: usize) {
        if !self.has(i) {
            self.bits[i / 64] |= 1 << (i % 64);
            self.keys.push(i);
        }
    }
    /// How much of what a node leads to doesn't show.
    pub fn hidden(&self, g: &Graph, dir: usize, i: usize) -> u32 {
        g.far[dir].row(i).iter().zip(&self.bits).map(|(a, b)| (a & !b).count_ones()).sum()
    }
}

impl Folds {
    pub fn start(g: &Graph, open: &[usize]) -> Folds {
        let n = g.nodes.len();
        let mut f = Folds {
            anchors: std::iter::once(0).chain(g.trusted.iter().copied()).collect(),
            open: [vec![false; n], vec![false; n]],
            limit: [vec![STEP; n], vec![STEP; n]],
            only: None,
            mask: 0,
        };
        for &i in open {
            f.open[DOWN][i] = true;
        }
        f
    }

    pub fn all(g: &Graph) -> Folds {
        let mut f = Folds::start(g, &[]);
        f.anchors = (0..g.nodes.len()).filter(|&i| g.nodes[i].next[UP].is_empty()).collect();
        f.open[DOWN].fill(true);
        f.limit[DOWN].fill(usize::MAX - 2);
        f
    }

    /// Only what rests on some of the trusted ideas, and the way down to it.
    pub fn filter(g: &Graph, mask: u32) -> Folds {
        fn walk(g: &Graph, f: &mut Folds, only: &mut [bool], i: usize) -> bool {
            let x = &g.nodes[i];
            if x.part {
                let fits = f.mask & x.needs != 0;
                only[i] |= fits;
                return fits;
            }
            let mut any = false;
            for &(j, _) in &x.next[DOWN] {
                any |= g.nodes[j].idea && walk(g, f, only, j);
            }
            if any {
                only[i] = true;
                f.open[DOWN][i] = true;
            }
            any
        }
        let mut f = Folds::start(g, &[]);
        f.mask = mask;
        f.anchors.retain(|&a| g.bit(a).is_none_or(|b| b & mask != 0));
        let mut only = vec![false; g.nodes.len()];
        walk(g, &mut f, &mut only, 0);
        for &t in &g.trusted {
            only[t] = true;
        }
        f.only = Some(only);
        f
    }

    pub fn shown(&self, g: &Graph) -> Shown {
        let mut s = Shown { bits: vec![0; g.nodes.len().div_ceil(64)], led: vec![false; g.nodes.len()], ..Shown::default() };
        let mut drawn = vec![false; g.links.len()];
        for &a in &self.anchors {
            s.add(a);
        }
        // What a node rests on, unless something says so already that it's unfolded into.
        let mut rests: Vec<u32> = g.nodes.iter().map(|x| if x.trusted { 0 } else { x.needs }).collect();
        let mut at = 0;
        while at < s.keys.len() {
            let k = s.keys[at];
            at += 1;
            for dir in [DOWN, UP] {
                if !self.open[dir][k] {
                    continue;
                }
                let all: Vec<(usize, usize)> = g.nodes[k].next[dir]
                    .iter()
                    .copied()
                    .filter(|&(j, _)| !g.nodes[j].idea || self.only.as_ref().is_none_or(|o| o[j]))
                    .collect();
                let m = self.limit[dir][k];
                let first = if all.len() <= m + 2 { all.len() } else { m };
                for (i, &(j, e)) in all.iter().enumerate() {
                    if i >= first && !s.has(j) {
                        continue;
                    }
                    s.add(j);
                    rests[g.links[e].from] &= !g.nodes[g.links[e].to].needs;
                    if !drawn[e] {
                        drawn[e] = true;
                        s.links.push(e);
                        s.led[g.links[e].to] = true;
                    }
                }
                if all.len() > first {
                    s.more.push((dir, k, all.len() - first));
                }
            }
        }
        for i in 0..s.keys.len() {
            let k = s.keys[i];
            if !g.nodes[k].trusted {
                let over = g.trusted.iter().enumerate().filter(|&(b, &t)| rests[k] >> b & 1 == 1 && s.has(t)).map(|(_, &t)| (k, t));
                let over: Vec<(usize, usize)> = over.collect();
                s.trust.extend(over);
                continue;
            }
            // On the trusted side, everything hangs from its idea.
            for &(j, e) in &g.nodes[k].next[UP] {
                if g.nodes[j].trusted && s.has(j) && !drawn[e] {
                    drawn[e] = true;
                    s.links.push(e);
                }
            }
        }
        s
    }

    pub fn more(&mut self, dir: usize, k: usize) {
        self.limit[dir][k] += 20;
    }

    /// Whether a node shows as unfolded in a direction.
    pub fn is_open(&self, s: &Shown, dir: usize, k: usize) -> bool {
        if dir == DOWN { self.open[DOWN][k] } else { s.led[k] }
    }

    pub fn fold(&mut self, g: &Graph, s: &Shown, dir: usize, k: usize) {
        if dir == DOWN {
            self.open[DOWN][k] = !self.open[DOWN][k];
        } else if !self.is_open(s, UP, k) {
            self.open[UP][k] = true;
        } else {
            self.open[UP][k] = false;
            self.anchors.retain(|&a| !g.leads(UP, k, a) || g.nodes[a].trusted);
            for a in 0..g.nodes.len() {
                if g.leads(UP, k, a) {
                    self.open[UP][a] = false;
                }
            }
            if !self.anchors.contains(&k) {
                self.anchors.push(k);
            }
            // Whatever still points up to a node that's gone now would bring it back.
            for u in 0..g.nodes.len() {
                if self.open[UP][u] && g.nodes[u].next[UP].iter().any(|&(z, _)| g.leads(UP, k, z)) {
                    self.open[UP][u] = false;
                }
            }
        }
    }

    /// Make sure that a node shows: open the way down to an idea, and put anything else on the board by itself.
    pub fn reach(&mut self, g: &Graph, k: usize, start: &[usize]) {
        fn path(g: &Graph, a: usize, k: usize, to: &mut Vec<usize>) -> bool {
            if a == k {
                return true;
            }
            for &(j, _) in &g.nodes[a].next[DOWN] {
                let x = &g.nodes[j];
                if x.idea && (!x.part || j == k) && path(g, j, k, to) {
                    to.push(a);
                    return true;
                }
            }
            false
        }
        if self.shown(g).has(k) {
            return;
        }
        if g.nodes[k].idea {
            if g.nodes[k].trusted {
                self.anchors.push(k);
                return;
            }
            if self.only.is_some() {
                *self = Folds::start(g, start);
            }
            if !self.anchors.contains(&0) {
                self.anchors.push(0);
            }
            let mut way = vec![];
            path(g, 0, k, &mut way);
            for a in way {
                self.open[DOWN][a] = true;
            }
        }
        if !self.shown(g).has(k) {
            self.anchors.push(k);
        }
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;

    /// 400 nodes that only link to later ones, the first 40 of them ideas. The last 20 are on the trusted side: 5 ideas, and what's in them.
    pub fn sample() -> Graph {
        let mut seed = 7u32;
        let mut dice = |n: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % n
        };
        let nodes: Vec<Node> = (0..400)
            .map(|i| Node {
                idea: i < 40 || (380..385).contains(&i),
                part: (10..40).contains(&i) || (380..385).contains(&i),
                trusted: i >= 380,
                needs: if i >= 380 { 1 << (i % 5) } else if i < 10 { 31 } else { 1 << (i % 5) | 1 << (i % 3) },
                name: format!("Node.number{i}"),
                ..Node::default()
            })
            .collect();
        let mut links: Vec<Link> = vec![];
        for to in (1..380).chain(385..400) {
            if to >= 385 {
                links.push(Link { from: 380 + to % 5, to, by_hand: true });
            }
            for _ in 0..3 {
                let from = if to < 10 { 0 } else if to < 40 { dice(10) } else { 10 + dice(to.min(380) - 10) };
                if !links.iter().any(|l| l.from == from && l.to == to) {
                    links.push(Link { from, to, by_hand: to < 40 });
                }
            }
        }
        Graph::new(nodes, links)
    }

    #[test]
    fn everything_shows_when_nothing_is_folded() {
        let g = sample();
        let s = Folds::all(&g).shown(&g);
        assert_eq!((s.keys.len(), s.links.len(), s.more.len()), (400, g.links.len(), 0));
        assert!((0..400).all(|i| s.hidden(&g, DOWN, i) == 0 && s.hidden(&g, UP, i) == 0));
    }

    #[test]
    fn every_node_can_be_reached() {
        let g = sample();
        for mask in [0, 1, 6, 16] {
            for k in 0..400 {
                let mut f = if mask == 0 { Folds::start(&g, &[0]) } else { Folds::filter(&g, mask) };
                f.reach(&g, k, &[0]);
                assert!(f.shown(&g).has(k), "{k} with {mask}");
            }
        }
    }

    #[test]
    fn a_filter_shows_what_rests_on_something() {
        let g = sample();
        let s = Folds::filter(&g, 0b10).shown(&g);
        assert!(s.keys.iter().all(|&i| !g.nodes[i].part || g.nodes[i].needs & 2 != 0));
        assert_eq!(s.keys.iter().filter(|&&i| g.nodes[i].part && !g.nodes[i].trusted).count(), g.resting(2));
        assert_eq!(s.keys.iter().filter(|&&i| g.nodes[i].trusted).count(), 1);
    }

    /// However it's folded: everything that shows has a way over the border to each trusted idea that it rests on, itself or through what it's unfolded into.
    #[test]
    fn the_border_never_hides_anything() {
        let g = sample();
        for f in [Folds::start(&g, &[]), Folds::start(&g, &[0, 1, 2, 12]), Folds::all(&g)] {
            let s = f.shown(&g);
            assert!(g.trusted.iter().all(|&t| s.has(t)));
            for &k in s.keys.iter().filter(|&&k| !g.nodes[k].trusted) {
                for (b, &t) in g.trusted.iter().enumerate().filter(|(b, _)| g.nodes[k].needs >> b & 1 == 1) {
                    let below = s.links.iter().any(|&e| g.links[e].from == k && g.nodes[g.links[e].to].needs >> b & 1 == 1);
                    assert!(s.trust.contains(&(k, t)) != below);
                }
            }
        }
    }

    #[test]
    fn folding_goes_both_ways() {
        let g = sample();
        for k in [5, 60, 200] {
            let mut f = Folds::start(&g, &[0]);
            f.reach(&g, k, &[0]);
            let before = f.shown(&g).keys;
            f.fold(&g, &f.shown(&g), DOWN, k);
            f.fold(&g, &f.shown(&g), DOWN, k);
            assert_eq!(before, f.shown(&g).keys);
            if !f.is_open(&f.shown(&g), UP, k) {
                f.fold(&g, &f.shown(&g), UP, k);
            }
            assert!(f.is_open(&f.shown(&g), UP, k));
            f.fold(&g, &f.shown(&g), UP, k);
            let s = f.shown(&g);
            assert!(s.has(k) && !s.keys.iter().any(|&a| g.leads(UP, k, a) && !g.nodes[a].trusted));
        }
    }
}
