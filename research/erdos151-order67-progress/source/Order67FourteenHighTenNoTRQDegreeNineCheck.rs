// Fixed local D cut with Q and R absent.
use std::env;

const N: usize = 14;
const FULL: u16 = (1 << N) - 1;
type Graph = [u16; N];
type Bound = [i16; 4]; // max bare, min deficit, min ordinary cost, max adjusted low
type Kind = (i16, i16); // bare degree, low bare degree

fn idx(bit: u16) -> usize {
    bit.trailing_zeros() as usize
}
fn bit(i: usize) -> u16 {
    1 << i
}
fn n(mask: u16) -> i16 {
    mask.count_ones() as i16
}
fn each(mut set: u16, mut f: impl FnMut(usize)) {
    while set != 0 {
        f(idx(set));
        set &= set - 1;
    }
}

fn bound_options((b, c): Kind) -> Vec<Bound> {
    let h = b - c;
    let opts = match (b, c) {
        (9, _) => vec![(5, (c - 1).max(0))],
        (8, 5) => vec![(3, 5)],
        (8, 3..=4) => vec![(3, c + 2)],
        (8, _) => vec![(0, c + 5)],
        (7, 6) => vec![(1, 6), (3, 7), (4, 8)],
        (7, 5) => vec![(1, 7)],
        (7, 4) => vec![(1, 9)],
        (7, 3) => vec![(0, 7), (1, 8)],
        (6, 5..=6) => vec![(0, c + 5)],
        _ => vec![(0, 13 - h)],
    };
    opts.into_iter().map(|(d, g)| [b, 7 - c, d, g]).collect()
}
fn high_types(h: i16) -> Vec<Kind> {
    (6..=9)
        .filter_map(|b| {
            let c = b - h;
            if !(0..=6).contains(&c) || (b == 9 && c >= 5) || (b, c) == (8, 6) {
                None
            } else {
                Some((b, c))
            }
        })
        .collect()
}
fn upper(domain: impl IntoIterator<Item = Bound>) -> Option<Bound> {
    let mut it = domain.into_iter();
    let mut a = it.next()?;
    for x in it {
        a[0] = a[0].max(x[0]);
        a[1] = a[1].min(x[1]);
        a[2] = a[2].min(x[2]);
        a[3] = a[3].max(x[3]);
    }
    Some(a)
}

#[derive(Clone, Copy)]
struct Probe {
    selected: u16,
    omitted: u16,
    lo_bare: i16,
    hi_deficit: i16,
    hi_cost: i16,
    lo_low: i16,
}
fn probe_for(mark: usize, old: u16, order: i16, selected: u16, r: i16) -> Probe {
    let t = n(selected);
    let center = (n(old & selected) + r - 2).max(0);
    let floor = if order == 9 { 52 } else { 63 };
    let ordinary_budget = if order == 9 { 19 } else { 36 };
    Probe {
        selected,
        omitted: FULL ^ (selected | bit(mark)),
        lo_bare: floor - 5 * (order - t) + center,
        hi_deficit: 5 * order + 28 - floor - r,
        hi_cost: ordinary_budget - center,
        lo_low: 15 * t + r + 106 - 17 * order,
    }
}
fn probe_supports(adj: &Graph, mark: usize, (b, c): Kind) -> Vec<Probe> {
    let old = adj[mark];
    let mut out = Vec::new();
    if b == 9 {
        out.push(probe_for(mark, old, 9, old, c));
    }
    for order in 9.max(b + 1)..=10 {
        let steps = order - b;
        let mut kept = old;
        loop {
            let r = (b - steps - n(kept)).max(0);
            let cap = (2 * steps).min(order - r - n(kept));
            if r <= c && cap >= 0 {
                let mut candidates = FULL ^ (old | bit(mark));
                each(kept, |i| candidates &= !adj[i]);
                fn add(
                    adj: &Graph,
                    mark: usize,
                    old: u16,
                    order: i16,
                    r: i16,
                    chosen: u16,
                    mut candidates: u16,
                    cap: i16,
                    out: &mut Vec<Probe>,
                ) {
                    out.push(probe_for(mark, old, order, chosen, r));
                    if cap == 0 {
                        return;
                    }
                    while candidates != 0 {
                        let i = idx(candidates);
                        candidates &= candidates - 1;
                        add(
                            adj,
                            mark,
                            old,
                            order,
                            r,
                            chosen | bit(i),
                            candidates & !adj[i],
                            cap - 1,
                            out,
                        );
                    }
                }
                add(adj, mark, old, order, r, kept, candidates, cap, &mut out);
            }
            if kept == 0 {
                break;
            }
            kept = (kept - 1) & old;
        }
    }
    out.sort_unstable_by_key(|p| (p.lo_bare, -n(p.selected)));
    out
}
fn probe_pass(p: &Probe, adj: &Graph, possible: &Graph, types: &[Bound; N]) -> bool {
    let mut sum = [0_i16; 4];
    let mut s = p.selected;
    while s != 0 {
        let i = idx(s);
        s &= s - 1;
        if adj[i] & p.selected != 0 {
            return false;
        }
        for k in 0..4 {
            sum[k] += types[i][k];
        }
    }
    if sum[0] < p.lo_bare || sum[1] > p.hi_deficit || sum[2] > p.hi_cost || sum[3] < p.lo_low {
        return false;
    }
    let mut s = p.omitted;
    while s != 0 {
        let i = idx(s);
        s &= s - 1;
        let excess = (n(adj[i] & p.selected) - 2).max(0);
        sum[0] -= excess;
        sum[1] += (2 - n(possible[i] & p.selected)).max(0);
        sum[2] += excess;
        if sum[0] < p.lo_bare || sum[1] > p.hi_deficit || sum[2] > p.hi_cost {
            return false;
        }
    }
    true
}

fn degree_nine_slots(
    adj: &Graph,
    d_max: &[i16; N],
    pure: &[bool; N],
    values: &[Bound; N],
    mark: usize,
    old_lows: i16,
) -> bool {
    let old = adj[mark];
    let need = |selected, retained| {
        probe_pass(
            &probe_for(mark, old, 10, selected, retained),
            adj,
            adj,
            values,
        )
    };
    let outside = FULL ^ (old | bit(mark));

    // A genuine uncovered append retains every old bare neighbor.
    if need(old, old_lows) {
        return true;
    }
    let mut possible_append = false;
    each(outside, |new| {
        if need(old | bit(new), old_lows) {
            possible_append = true;
        }
    });
    if possible_append {
        return true;
    }

    let mut dsum = 13 * old_lows;
    let mut max_private = 0;
    each(old, |anchor| {
        let d = d_max[anchor];
        dsum += d;
        let pure = pure[anchor];
        let kept = old ^ bit(anchor);
        let pool = if pure { outside & adj[anchor] } else { outside };
        let mut can_swap = need(kept, old_lows);
        each(pool, |i| {
            can_swap |= need(kept | bit(i), old_lows);
            each(pool & !(bit(i) - 1) & !bit(i), |j| {
                can_swap |= need(kept | bit(i) | bit(j), old_lows);
            });
        });
        max_private += if can_swap {
            5
        } else if pure {
            1
        } else {
            2
        };
    });
    if old_lows > 0 {
        let mut high_holders = outside;
        each(old, |i| high_holders &= !adj[i]);
        let low_capacity = if need(old, old_lows - 1) { 5 } else { 2 };
        max_private += low_capacity * old_lows + n(high_holders);
    }
    max_private >= 2 * 58 + 7 - dsum
}
fn can_append_extras(
    adj: &Graph,
    values: &[Bound; N],
    pure: &[bool; N],
    allowed_w: Option<u16>,
    mark: usize,
    (b, c): Kind,
) -> bool {
    let old = adj[mark];
    let mut pool = FULL ^ (old | bit(mark));
    for i in 0..N {
        if pure[i] || adj[i] & old != 0 {
            pool &= !bit(i);
        }
    }
    if let Some(neighbors) = allowed_w {
        if mark == N - 1 {
            pool &= neighbors;
        } else if neighbors & bit(mark) == 0 {
            pool &= !bit(N - 1);
        }
    }
    fn go(
        adj: &Graph,
        values: &[Bound; N],
        mark: usize,
        old: u16,
        c: i16,
        s: u16,
        mut pool: u16,
        left: i16,
    ) -> bool {
        if probe_pass(&probe_for(mark, old, 10, s, c), adj, adj, values) {
            return true;
        }
        if left == 0 {
            return false;
        }
        while pool != 0 {
            let i = idx(pool);
            pool &= pool - 1;
            if go(
                adj,
                values,
                mark,
                old,
                c,
                s | bit(i),
                pool & !adj[i],
                left - 1,
            ) {
                return true;
            }
        }
        false
    }
    go(adj, values, mark, old, c, old, pool, 10 - b)
}

fn can_append_eight_extra(
    adj: &Graph,
    values: &[Bound; N],
    mark: usize,
    c: i16,
    added: Option<usize>,
) -> bool {
    let old = adj[mark];
    let original = old | added.map_or(0, bit);
    let mut first = probe_for(mark, old, 9, original, c);
    first.hi_cost -= 1;
    if added.is_none() {
        first.lo_low += 1;
    }
    if probe_pass(&first, adj, adj, values) {
        return true;
    }
    let mut kept = original;
    loop {
        let missing = n(original) - n(kept);
        if missing <= 1 {
            let r = if missing == 0 { (c - 1).max(0) } else { c };
            let mut outside = FULL ^ (original | bit(mark));
            each(kept, |i| outside &= !adj[i]);
            let possible = |s| {
                let mut p = probe_for(mark, old, 10, s, r);
                if added.is_some_and(|x| kept & bit(x) != 0) {
                    p.hi_cost -= 1;
                }
                probe_pass(&p, adj, adj, values)
            };
            if possible(kept) {
                return true;
            }
            let mut found = false;
            each(outside, |i| {
                if possible(kept | bit(i)) {
                    found = true;
                }
                each(outside & !adj[i] & !(bit(i) - 1) & !bit(i), |j| {
                    if possible(kept | bit(i) | bit(j)) {
                        found = true;
                    }
                });
            });
            if found {
                return true;
            }
        }
        if kept == 0 {
            break;
        }
        kept = (kept - 1) & original;
    }
    false
}

fn can_have_nonbare_eight(
    adj: &Graph,
    values: &[Bound; N],
    pure: &[bool; N],
    allow_w: Option<u16>,
    mark: usize,
    c: i16,
) -> bool {
    let old = adj[mark];
    if can_append_eight_extra(adj, values, mark, c, None) {
        return true;
    }
    let mut any = false;
    each(FULL ^ (old | bit(mark)), |i| {
        if pure[i]
            || adj[i] & old != 0
            || (i == N - 1 && allow_w.is_some_and(|a| a & bit(mark) == 0))
        {
            return;
        }
        if can_append_eight_extra(adj, values, mark, c, Some(i)) {
            any = true;
        }
    });
    any
}

fn check_ordinary(
    adj: &Graph,
    kinds: &[Kind; N],
    input_values: &[Bound; N],
    domains: &[Vec<Label>],
    chosen: &[usize; N],
) -> bool {
    let mut values = *input_values;
    let mut d_max = std::array::from_fn(|i| match kinds[i] {
        (9, _) => 9,
        (8, 3..=5) => 10,
        (7, 4..=6) => 12,
        _ => 13,
    });
    let mut pure = std::array::from_fn(|i| kinds[i].0 == 9);
    loop {
        let mut update = false;
        for i in 0..N {
            let (b, c) = kinds[i];
            let mut proposed = d_max[i];
            let mut becomes_pure = false;
            if b == 8 && !pure[i] {
                if !can_have_nonbare_eight(adj, &values, &pure, None, i, c) {
                    proposed = 8;
                    becomes_pure = true;
                } else if proposed > 10 && !can_append_extras(adj, &values, &pure, None, i, (b, c))
                {
                    proposed = 10;
                }
            } else if b == 7
                && proposed > 12
                && !can_append_extras(adj, &values, &pure, None, i, (b, c))
            {
                proposed = 12;
            }
            if proposed == d_max[i] && !becomes_pure {
                continue;
            }
            update = true;
            d_max[i] = proposed;
            pure[i] |= becomes_pure;
            values[i][2] = values[i][2].max(13 - d_max[i] + i16::from(pure[i]));
            values[i][3] = values[i][3].min(d_max[i] - (b - c) - i16::from(pure[i]));
        }
        if !update {
            break;
        }
    }
    if (0..N).any(|i| {
        !domains[i][chosen[i]]
            .probes
            .iter()
            .any(|p| probe_pass(p, adj, adj, &values))
    }) {
        return false;
    }
    if (0..N)
        .any(|i| kinds[i].0 == 9 && !degree_nine_slots(adj, &d_max, &pure, &values, i, kinds[i].1))
    {
        return false;
    }
    true
}
struct Label {
    kind: Kind,
    bound: Bound,
    probes: Vec<Probe>,
}

fn load_probes(adj: &Graph, i: usize, kind: Kind) -> Vec<Probe> {
    let mut probes = probe_supports(adj, i, kind);
    if kind == (9, 4) {
        probes.retain(|p| p.selected == adj[i] && p.lo_bare == 39);
    }
    probes
}
fn typed(
    adj: &Graph,
    known: &[Option<(Kind, Bound)>; N],
    mut witness: impl FnMut(&[Kind; N]),
) -> u64 {
    let potential: Vec<Vec<(Kind, Bound)>> = (0..N)
        .map(|i| {
            if let Some(pair) = known[i] {
                vec![pair]
            } else {
                high_types(n(adj[i]))
                    .into_iter()
                    .flat_map(|kind| {
                        bound_options(kind)
                            .into_iter()
                            .map(move |bound| (kind, bound))
                    })
                    .collect()
            }
        })
        .collect();
    let mut values = [[0; 4]; N];
    for i in 0..N {
        match upper(potential[i].iter().map(|(_, bound)| *bound)) {
            Some(b) => values[i] = b,
            None => return 0,
        }
    }
    let mut domains: Vec<Vec<Label>> = (0..N)
        .map(|i| {
            potential[i]
                .iter()
                .map(|&(kind, bound)| Label {
                    kind,
                    bound,
                    probes: load_probes(adj, i, kind)
                        .into_iter()
                        .filter(|p| probe_pass(p, adj, adj, &values))
                        .collect(),
                })
                .filter(|x| !x.probes.is_empty())
                .collect()
        })
        .collect();
    loop {
        let mut changed = false;
        for i in 0..N {
            let old = domains[i].len();
            domains[i].retain(|x| x.probes.iter().any(|p| probe_pass(p, adj, adj, &values)));
            if domains[i].is_empty() {
                return 0;
            }
            if domains[i].len() != old {
                changed = true;
                values[i] = upper(domains[i].iter().map(|x| x.bound)).unwrap();
            }
        }
        if !changed {
            break;
        }
    }
    let mut order: Vec<_> = (0..N).collect();
    order.sort_unstable_by_key(|&i| domains[i].len());
    fn visit(
        step: usize,
        order: &[usize],
        domains: &[Vec<Label>],
        values: &mut [Bound; N],
        chosen: &mut [usize; N],
        adj: &Graph,
        witness: &mut impl FnMut(&[Kind; N]),
    ) -> u64 {
        if step == N {
            let kinds = std::array::from_fn(|i| domains[i][chosen[i]].kind);
            if !check_ordinary(adj, &kinds, values, domains, chosen) {
                return 0;
            }
            witness(&kinds);
            return 1;
        }
        let i = order[step];
        let previous = values[i];
        let mut count = 0;
        for (j, label) in domains[i].iter().enumerate() {
            values[i] = label.bound;
            chosen[i] = j;
            if (0..N).all(|v| {
                if chosen[v] != usize::MAX {
                    domains[v][chosen[v]]
                        .probes
                        .iter()
                        .any(|p| probe_pass(p, adj, adj, values))
                } else {
                    domains[v]
                        .iter()
                        .any(|x| x.probes.iter().any(|p| probe_pass(p, adj, adj, values)))
                }
            }) {
                count += visit(step + 1, order, domains, values, chosen, adj, witness);
            }
        }
        values[i] = previous;
        chosen[i] = usize::MAX;
        count
    }
    visit(
        0,
        &order,
        &domains,
        &mut values,
        &mut [usize::MAX; N],
        adj,
        &mut witness,
    )
}

#[derive(Default, Debug)]
struct Counts {
    cuts: u64,
    completions: u64,
    pretyped: u64,
    shapes: u64,
    labels: u64,
    pruned: u64,
}
struct Search {
    known: [Option<(Kind, Bound)>; N],
    forced: Graph,
    possible: Graph,
    edges: Vec<(usize, usize)>,
    pairs: Vec<(usize, usize)>,
    probes: Vec<Vec<Probe>>,
    core_mask_maps: Vec<Vec<u16>>,
    intervals: Vec<Vec<Vec<Option<Bound>>>>,
    c: Counts,
    examples: u8,
}
impl Search {
    fn survives(&self, exact: bool) -> bool {
        let mut types = [[0; 4]; N];
        for i in 0..N {
            let lo = n(self.forced[i]) as usize;
            let hi = if exact {
                lo
            } else {
                n(self.possible[i]) as usize
            };
            match self.intervals[i][lo][hi] {
                Some(x) => types[i] = x,
                None => return false,
            };
        }
        let potential = if exact { &self.forced } else { &self.possible };
        self.probes.iter().all(|list| {
            list.iter()
                .any(|p| probe_pass(p, &self.forced, potential, &types))
        })
    }
    fn ordered(&self) -> bool {
        self.pairs.iter().all(|&(a, b)| {
            let different = ((self.forced[a] ^ self.forced[b])
                | (self.forced[a] ^ self.possible[a])
                | (self.forced[b] ^ self.possible[b]))
                & !(bit(a) | bit(b));
            different == 0 || {
                let first = bit(idx(different));
                self.forced[a] & first == 0 || self.possible[b] & first != 0
            }
        })
    }
    fn complete(&mut self, k: usize) {
        if !self.ordered() {
            return;
        }
        if k == self.edges.len() {
            self.c.completions += 1;
            if !self.survives(true) {
                return;
            }
            self.c.pretyped += 1;
            let mut example = None;
            let count = typed(&self.forced, &self.known, |kind| {
                if example.is_none() {
                    example = Some(*kind);
                }
            });
            if count != 0 {
                self.c.shapes += 1;
                self.c.labels += count;
                if self.examples < 3 {
                    eprintln!("Survivor {:?} {:?}", self.forced, example);
                    self.examples += 1;
                }
            }
            return;
        }
        if k % 6 == 0 && !self.survives(false) {
            self.c.pruned += 1;
            return;
        }
        let (a, b) = self.edges[k];
        self.possible[a] ^= bit(b);
        self.possible[b] ^= bit(a);
        self.complete(k + 1);
        self.possible[a] |= bit(b);
        self.possible[b] |= bit(a);
        if self.forced[a] & self.forced[b] == 0 {
            self.forced[a] |= bit(b);
            self.forced[b] |= bit(a);
            self.complete(k + 1);
            self.forced[a] ^= bit(b);
            self.forced[b] ^= bit(a);
        }
    }
    fn run_cut(&mut self, cols: &[u16], at_mark: u16, core: usize) {
        if self.core_mask_maps.iter().any(|map| {
            let mut other: Vec<_> = cols.iter().map(|&x| map[x as usize]).collect();
            other.sort_unstable();
            other.as_slice() < cols
        }) {
            return;
        }
        self.c.cuts += 1;
        self.forced = [0; N];
        let start = core + 1;
        self.forced[core] = at_mark;
        each(at_mark, |i| self.forced[i] |= bit(core));
        for (j, &col) in cols.iter().enumerate() {
            let x = start + j;
            self.forced[x] = col;
            each(col, |i| self.forced[i] |= bit(x));
        }
        self.possible = self.forced;
        self.edges.clear();
        self.pairs.clear();
        for i in start..N {
            if i + 1 < N && cols[i - start] == cols[i + 1 - start] {
                self.pairs.push((i, i + 1));
            }
            for j in i + 1..N {
                if self.forced[i] & self.forced[j] == 0 {
                    self.edges.push((i, j));
                    self.possible[i] |= bit(j);
                    self.possible[j] |= bit(i);
                }
            }
        }
        self.probes = (0..start)
            .map(|i| load_probes(&self.forced, i, self.known[i].unwrap().0))
            .collect();
        self.probes.sort_unstable_by_key(|a| a.len());
        self.complete(0);
    }
    fn paint(
        &mut self,
        col: &mut Vec<u16>,
        row: &mut [i16],
        start: u16,
        slots: i16,
        extra: i16,
        short: i16,
        mark: u16,
        core: usize,
    ) {
        if slots == 0 {
            if row.iter().all(|&x| x == 0) {
                self.run_cut(col, mark, core);
            }
            return;
        }
        let total: i16 = row.iter().sum();
        if total > 2 * slots + extra || total < 2 * slots - short || row.iter().any(|&x| x > slots)
        {
            return;
        }
        for mask in start..1 << core {
            let e = (n(mask) - 2).max(0);
            let s = (2 - n(mask)).max(0);
            if e > extra || s > short || (0..core).any(|i| mask & bit(i) != 0 && row[i] == 0) {
                continue;
            }
            each(mask, |i| row[i] -= 1);
            col.push(mask);
            self.paint(col, row, mask, slots - 1, extra - e, short - s, mark, core);
            col.pop();
            each(mask, |i| row[i] += 1);
        }
    }
}

fn core_mask_maps(core: &[(i16, i16, i16, i16)], at_mark: u16) -> Vec<Vec<u16>> {
    fn visit(
        core: &[(i16, i16, i16, i16)],
        at_mark: u16,
        order: &mut Vec<usize>,
        used: u16,
        out: &mut Vec<Vec<u16>>,
    ) {
        let i = order.len();
        if i == core.len() {
            if order.iter().enumerate().all(|(i, &j)| i == j) {
                return;
            }
            out.push(
                (0..1 << core.len())
                    .map(|mask| {
                        let mut transformed = 0;
                        each(mask, |i| transformed |= bit(order[i]));
                        transformed
                    })
                    .collect(),
            );
            return;
        }
        for j in 0..core.len() {
            if used & bit(j) != 0
                || core[i] != core[j]
                || ((at_mark >> i) & 1) != ((at_mark >> j) & 1)
            {
                continue;
            }
            order.push(j);
            visit(core, at_mark, order, used | bit(j), out);
            order.pop();
        }
    }
    let mut out = Vec::new();
    visit(core, at_mark, &mut Vec::new(), 0, &mut out);
    out
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let only = args.get(1).map(|x| x.parse::<usize>().unwrap());
    let rows: Vec<Vec<(i16, i16, i16, i16)>> = vec![
        vec![
            (6, 4, 0, 11),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
            (9, 4, 5, 3),
        ],
        vec![
            (6, 4, 0, 11),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (6, 4, 0, 11),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
            (9, 4, 5, 3),
        ],
        vec![
            (6, 5, 0, 10),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
            (9, 4, 5, 3),
        ],
        vec![
            (6, 5, 0, 10),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (9, 4, 5, 3),
        ],
        vec![
            (6, 5, 0, 10),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 2, 0, 8),
            (7, 4, 1, 9),
            (7, 4, 1, 9),
            (9, 4, 5, 3),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 2, 0, 8),
            (7, 4, 1, 9),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 2, 0, 8),
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 2, 0, 8),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 3, 1, 8),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 3, 1, 8),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 4, 1, 9),
            (8, 1, 0, 6),
            (8, 5, 3, 5),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (9, 3, 5, 2),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 5, 1, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 6, 1, 6),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 6, 3, 7),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 6, 3, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 1, 0, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 3, 3, 5),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 4, 1, 9),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 5, 1, 7),
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 5, 1, 7),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 5, 1, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 6, 1, 6),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 6, 3, 7),
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (9, 4, 5, 3),
        ],
        vec![
            (7, 6, 3, 7),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 6, 3, 7),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 6, 3, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 6, 4, 8),
            (8, 1, 0, 6),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 3, 3, 5),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 4, 3, 6),
        ],
        vec![
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 4, 3, 6),
            (8, 5, 3, 5),
        ],
        vec![
            (7, 6, 4, 8),
            (8, 2, 0, 7),
            (8, 2, 0, 7),
            (8, 5, 3, 5),
            (8, 5, 3, 5),
        ],
    ];
    let profile_count = rows.len();
    assert_eq!(profile_count, 40);
    if let Some(index) = only {
        assert!(index < profile_count, "profile index is out of range");
    }
    let mut totals = Counts::default();
    for (index, core) in rows.into_iter().enumerate() {
        if only.is_some_and(|j| j != index) {
            continue;
        }
        let mut known = [None; N];
        for (i, &(b, c, o, l)) in core.iter().enumerate() {
            known[i] = Some(((b, c), [b, 7 - c, o, l]));
        }
        known[5] = Some(((9, 4), [9, 3, 5, 3]));
        let intervals = (0..N)
            .map(|i| {
                (0..N)
                    .map(|lo| {
                        (0..N)
                            .map(|hi| {
                                if lo > hi {
                                    return None;
                                }
                                if let Some((_, v)) = known[i] {
                                    return Some(v);
                                }
                                upper(
                                    (lo..=hi)
                                        .flat_map(|h| high_types(h as i16))
                                        .flat_map(bound_options),
                                )
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let mut search = Search {
            known,
            forced: [0; N],
            possible: [0; N],
            edges: vec![],
            pairs: vec![],
            probes: vec![],
            core_mask_maps: core_mask_maps(&core, 31),
            intervals,
            c: Counts::default(),
            examples: 0,
        };
        let delta: i16 = core.iter().map(|&(_, c, _, _)| 6 - c).sum();
        let sum: i16 = core.iter().map(|&(b, _, _, _)| b).sum();
        let mut row: Vec<i16> = core.iter().map(|&(b, c, _, _)| b - c - 1).collect();
        search.paint(&mut Vec::new(), &mut row, 0, 8, sum - 39, 12 - delta, 31, 5);
        println!("{index} {core:?} {:?}", search.c);
        assert_eq!(search.c.shapes, 0, "unexcluded high graph in profile {index}");
        assert_eq!(search.c.labels, 0, "unexcluded type assignment in profile {index}");
        totals.cuts += search.c.cuts;
        totals.completions += search.c.completions;
        totals.pretyped += search.c.pretyped;
        totals.pruned += search.c.pruned;
    }
    if only.is_none() {
        assert_eq!(
            (totals.cuts, totals.completions, totals.pretyped, totals.pruned),
            (837, 605_434, 495_970, 19_961),
            "unexpected full replay counts"
        );
        println!("Total {profile_count} profiles {totals:?}");
    }
}
