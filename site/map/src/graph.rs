//! The graph, and which part of it is showing: what the starting nodes lead to, through every node that isn't folded.

pub const DOWN: usize = 0;
pub const UP: usize = 1;
/// How many neighbours a node shows at first.
const STEP: usize = 12;

#[derive(Default)]
pub struct Node {
    pub look: u8,
    pub idea: bool,
    /// 0 is an idea that holds others, or no idea at all. 1 to 5 are the states, in the page's order.
    pub state: u8,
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
        Graph { nodes, links, far }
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
    /// The states that the filter lets through, one bit each.
    pub mask: u32,
}

/// What shows.
#[derive(Default)]
pub struct Shown {
    pub keys: Vec<usize>,
    bits: Vec<u64>,
    pub links: Vec<usize>,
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
            anchors: vec![0],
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

    /// Only the ideas in some states, and the way down to them.
    pub fn filter(g: &Graph, mask: u32) -> Folds {
        fn walk(g: &Graph, f: &mut Folds, only: &mut [bool], i: usize) -> bool {
            let x = &g.nodes[i];
            if x.state > 0 {
                let fits = f.mask >> (x.state - 1) & 1 == 1;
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
        let mut only = vec![false; g.nodes.len()];
        walk(g, &mut f, &mut only, 0);
        f.only = Some(only);
        f
    }

    pub fn shown(&self, g: &Graph) -> Shown {
        let mut s = Shown { bits: vec![0; g.nodes.len().div_ceil(64)], led: vec![false; g.nodes.len()], ..Shown::default() };
        let mut drawn = vec![false; g.links.len()];
        for &a in &self.anchors {
            s.add(a);
        }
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
            self.anchors.retain(|&a| !g.leads(UP, k, a));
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
                if x.idea && (x.state == 0 || j == k) && path(g, j, k, to) {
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

    /// 400 nodes that only link to later ones, the first 40 of them ideas.
    pub fn sample() -> Graph {
        let mut seed = 7u32;
        let mut dice = |n: usize| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % n
        };
        let nodes: Vec<Node> = (0..400)
            .map(|i| Node { idea: i < 40, state: if !(10..40).contains(&i) { 0 } else { (i % 5 + 1) as u8 }, name: format!("Node.number{i}"), ..Node::default() })
            .collect();
        let mut links: Vec<Link> = vec![];
        for to in 1..400 {
            for _ in 0..3 {
                let from = if to < 10 { 0 } else if to < 40 { dice(10) } else { 10 + dice(to - 10) };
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
    fn a_filter_shows_only_its_states() {
        let g = sample();
        let s = Folds::filter(&g, 0b10).shown(&g);
        assert!(s.keys.iter().all(|&i| matches!(g.nodes[i].state, 0 | 2)));
        assert!(s.keys.iter().filter(|&&i| g.nodes[i].state == 2).count() > 3);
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
            assert!(s.has(k) && !s.keys.iter().any(|&a| g.leads(UP, k, a)));
        }
    }
}
