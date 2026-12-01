//! Optimistic high graph screen around an R with four R high neighbors.
use std::collections::BTreeSet;

const N: usize = 14;
const ALL: u16 = (1 << N) - 1;
const R: (i16, i16) = (9, 5);
type Graph = [u16; N];
type Measure = [i16; 5]; // bare, deficit, ordinary cost, adjusted low, ordinary degree plus capacity

fn bit(i: usize) -> u16 {
    1 << i
}
fn card(set: u16) -> i16 {
    set.count_ones() as i16
}
fn members(mut set: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == 0 {
            return None;
        }
        let index = set.trailing_zeros() as usize;
        set &= set - 1;
        Some(index)
    })
}
fn connect(graph: &mut Graph, u: usize, v: usize) {
    graph[u] |= bit(v);
    graph[v] |= bit(u);
}

fn measure((b, c): (i16, i16), ordinary_high_upper: i16) -> Measure {
    if (b, c) == R {
        return [9, 1, 5, 4, 10];
    }
    let low = match (b, c) {
        (9, _) | (8, 4 | 5) => c + 2,
        (8, 6) => 6,
        (7, 5 | 6) => c + 2,
        (7, 3 | 4) => c + 5,
        (7, _) => 13 - (b - c),
        (6, _) => (13 - (b - c)).min(11),
        _ => 13 - (b - c),
    };
    let max_degree = match (b, c) {
        (9, _) => 11,
        (8, 6) => 10,
        (8, 5) | (7, 6) => 12,
        _ => 13,
    };
    let degree = max_degree.min(low + ordinary_high_upper);
    [b, 6 - c, 13 - degree, low, degree + 2]
}

#[derive(Clone, Copy)]
struct Probe {
    order: i16,
    chosen: u16,
    bare: i16,
    deficit: i16,
    ordinary_cost: i16,
    adjusted_low: i16,
    degree_capacity: i16,
}

impl Probe {
    fn passes(self, domain: &[Measure; N]) -> bool {
        let mut sum = [0; 5];
        for v in members(self.chosen) {
            for (total, &value) in sum.iter_mut().zip(&domain[v]) {
                *total += value;
            }
        }
        sum[0] >= self.bare
            && sum[1] <= self.deficit
            && sum[2] <= self.ordinary_cost
            && sum[3] >= self.adjusted_low
            && sum[4] >= self.degree_capacity
    }
}

fn add_supports(
    graph: &Graph,
    chosen: u16,
    mut candidates: u16,
    cap: i16,
    action: &mut impl FnMut(u16),
) {
    action(chosen);
    if cap == 0 {
        return;
    }
    while candidates != 0 {
        let vertex = candidates.trailing_zeros() as usize;
        candidates &= candidates - 1;
        add_supports(
            graph,
            chosen | bit(vertex),
            candidates & !graph[vertex],
            cap - 1,
            action,
        );
    }
}

fn probes(
    graph: &Graph,
    mark: usize,
    (b, c): (i16, i16),
    optimism: &[Measure; N],
    low_append: i16,
) -> Vec<Probe> {
    if b == 6 && low_append == 0 {
        return Vec::new();
    } // Bare-six paths may stop at eight in this relaxation.
    let old = graph[mark];
    let mut result = Vec::new();
    for order in 9..=10 {
        let floor = if order == 9 { 52 } else { 63 };
        let ordinary_budget = if order == 9 { 19 } else { 36 };
        let moves = order - b - low_append;
        if moves < 0 {
            continue;
        }
        let mut kept = old;
        loop {
            let r = (b - moves - card(kept)).max(0);
            let cap = (2 * moves).min(order - r - card(kept));
            if r <= c && cap >= 0 {
                let mut candidates = ALL & !(old | bit(mark));
                for v in members(kept) {
                    candidates &= !graph[v];
                }
                add_supports(graph, kept, candidates, cap, &mut |chosen| {
                    let t = card(chosen);
                    let center = (card(kept) + r - 2).max(0);
                    let mut excess = center;
                    let mut shortage = 0;
                    for v in members(ALL & !(chosen | bit(mark))) {
                        let edges = card(graph[v] & chosen);
                        excess += (edges - 2).max(0);
                        shortage += (2 - edges).max(0);
                    }
                    let probe = Probe {
                        order,
                        chosen,
                        bare: floor - 5 * (order - t) + excess,
                        deficit: 5 * order + 28 - t - r - floor - shortage,
                        ordinary_cost: ordinary_budget - excess,
                        adjusted_low: 15 * t + r + 106 - 17 * order,
                        degree_capacity: if order == 9 && (b, c) == R && low_append == 0 {
                            48
                        } else {
                            0
                        },
                    };
                    if probe.passes(optimism) {
                        result.push(probe);
                    }
                });
            }
            if kept == 0 {
                break;
            }
            kept = (kept - 1) & old;
        }
    }
    result
}

struct Kind {
    label: (i16, i16),
    measure: Measure,
    probes: Vec<Probe>,
}

fn extrema(iter: impl Iterator<Item = Measure>) -> Option<Measure> {
    iter.reduce(|a, b| {
        [
            a[0].max(b[0]),
            a[1].min(b[1]),
            a[2].min(b[2]),
            a[3].max(b[3]),
            a[4].max(b[4]),
        ]
    })
}

fn interior_mate(graph: &Graph, mark: usize) -> Option<usize> {
    let old = graph[mark];
    let beyond = ALL & !(old | bit(mark));
    let distant: Vec<_> = members(beyond).filter(|&v| old & graph[v] == 0).collect();
    if distant.len() != 1 {
        return None;
    }
    let mate = distant[0];
    if card(graph[mate]) != 4 {
        return None;
    }
    let chosen = old | bit(mate);
    if members(ALL & !(chosen | bit(mark))).any(|v| card(graph[v] & chosen) != 2) {
        return None;
    }
    Some(mate)
}

fn can_finish_ten(
    graph: &Graph,
    mark: usize,
    chosen: u16,
    r: i16,
    measures: &[Measure; N],
) -> bool {
    let t = card(chosen);
    let mut excess = (card(graph[mark] & chosen) + r - 2).max(0);
    let mut shortage = 0;
    for v in members(ALL & !(chosen | bit(mark))) {
        let edges = card(graph[v] & chosen);
        excess += (edges - 2).max(0);
        shortage += (2 - edges).max(0);
    }
    Probe {
        order: 10,
        chosen,
        bare: 63 - 5 * (10 - t) + excess,
        deficit: 15 - t - r - shortage,
        ordinary_cost: 36 - excess,
        adjusted_low: 15 * t + r - 64,
        degree_capacity: 0,
    }
    .passes(measures)
}

fn boundary_slots(
    graph: &Graph,
    possible: &Graph,
    mark: usize,
    pure: &[bool; N],
    measures: &[Measure; N],
) -> bool {
    let old = graph[mark];
    let outside = ALL & !(old | bit(mark));
    let mut q_lower = 58;
    let mut high_capacity = 0;
    let mut low_candidates = outside;
    for v in members(old) {
        q_lower -= measures[v][4] - if pure[v] { 1 } else { 2 };
        low_candidates &= !graph[v];
        let survivors = old ^ bit(v);
        let pool = members(outside & possible[v])
            .filter(|&w| {
                (graph[v] & bit(w) != 0 || !(pure[v] || pure[w])) && graph[w] & survivors == 0
            })
            .fold(0, |set, w| set | bit(w));
        let can_pair = members(pool).any(|x| {
            members(pool & !graph[x] & !((bit(x) << 1) - 1))
                .any(|y| can_finish_ten(graph, mark, survivors | bit(x) | bit(y), 5, measures))
        });
        high_capacity += match (pure[v], can_pair) {
            (true, true) | (false, false) => 2,
            (true, false) => 1,
            (false, true) => 5,
        };
    }
    let h = card(low_candidates);
    if high_capacity + 10 + h < q_lower {
        return false;
    }
    if high_capacity + 10 >= q_lower {
        return true;
    }
    let can_mix =
        members(low_candidates).any(|v| can_finish_ten(graph, mark, old | bit(v), 4, measures));
    if can_mix {
        return true;
    }
    if high_capacity + 10 + (3 * h) / 5 < q_lower {
        return false;
    }
    members(low_candidates).any(|x| {
        members(low_candidates & !graph[x] & !((bit(x) << 1) - 1))
            .any(|y| can_finish_ten(graph, mark, old | bit(x) | bit(y), 4, measures))
    })
}

fn after_purity(
    graph: &Graph,
    possible: &Graph,
    domains: &[Vec<Kind>; N],
    chosen: &[usize; N],
    initial: &[Measure; N],
    is_r: &[bool; N],
) -> bool {
    let mut measures = *initial;
    let mut pure = *is_r;
    loop {
        let mut changed = false;
        for v in 6..N {
            let label = domains[v][chosen[v]].label;
            if pure[v] {
                continue;
            }
            let (b, c) = label;
            if probes(graph, v, label, &measures, 1).is_empty() {
                // No ordinary triangle can lie in the highs in this cut. Any
                // nonbare high edge would also require an ordinary low extra.
                pure[v] = true;
                measures[v] = [b, 6 - c, 14 - b, c - 1, b + 1];
                changed = true;
            } else if b <= 8
                && measures[v][3] > c + 2
                && probes(graph, v, label, &measures, 2).is_empty()
            {
                // Three nonbare low neighbors in the triangle-free link
                // would contain two nonadjacent vertices that can append.
                let degree = (measures[v][4] - 2).min(card(possible[v]) + c + 2);
                measures[v] = [b, 6 - c, 13 - degree, c + 2, degree + 2];
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (0..N).all(|v| {
        let k = &domains[v][chosen[v]];
        if is_r[v] && members(graph[v]).all(|i| is_r[i]) {
            return true;
        }
        (k.label.0 == 6 || k.probes.iter().any(|p| p.passes(&measures)))
            && (!is_r[v] || boundary_slots(graph, possible, v, &pure, &measures))
    })
}

fn label_graph(
    graph: &Graph,
    possible: &Graph,
    domains: &[Vec<Kind>; N],
    order: &[usize],
    chosen: &mut [usize; N],
    measures: &mut [Measure; N],
    mates: &[Option<usize>; N],
) -> bool {
    let forced_r: [bool; N] = std::array::from_fn(|v| {
        if chosen[v] == usize::MAX {
            domains[v].iter().all(|k| k.label == R)
        } else {
            domains[v][chosen[v]].label == R
        }
    });
    let possible_r: [bool; N] = std::array::from_fn(|v| {
        if chosen[v] == usize::MAX {
            domains[v].iter().any(|k| k.label == R)
        } else {
            forced_r[v]
        }
    });
    for v in 0..N {
        let can_pass = |k: &Kind| {
            if k.label == R && members(graph[v]).all(|i| forced_r[i]) {
                return mates[v].is_some_and(|m| possible_r[m]);
            }
            k.label.0 == 6 || k.probes.iter().any(|probe| probe.passes(measures))
        };
        let pass = if chosen[v] == usize::MAX {
            domains[v].iter().any(can_pass)
        } else {
            can_pass(&domains[v][chosen[v]])
        };
        if !pass {
            return false;
        }
    }
    let Some((&v, rest)) = order.split_first() else {
        let pass = !forced_r.iter().all(|&r| r)
            && after_purity(graph, possible, domains, chosen, measures, &forced_r);
        if pass {
            let labels: Vec<_> = (0..N).map(|v| domains[v][chosen[v]].label).collect();
            for v in 0..N {
                if labels[v] == R && members(graph[v]).any(|w| labels[w] != R) {
                    assert!(probes(graph, v, R, measures, 0)
                        .iter()
                        .all(|p| p.order == 9));
                }
            }
            println!("  witness {labels:?}");
        }
        return pass;
    };
    let previous = measures[v];
    let mut pass = false;
    for (index, k) in domains[v].iter().enumerate() {
        chosen[v] = index;
        measures[v] = k.measure;
        if label_graph(graph, possible, domains, rest, chosen, measures, mates) {
            pass = true;
        }
    }
    chosen[v] = usize::MAX;
    measures[v] = previous;
    pass
}

fn survives(graph: &Graph, possible: &Graph) -> (bool, bool) {
    let mut domains: [Vec<Kind>; N] = std::array::from_fn(|v| {
        (6..=9)
            .filter_map(|b| {
                let c = b - card(graph[v]);
                let label = (b, c);
                if !(0..=6).contains(&c) || label == (9, 6) || (v < 6 && label != R) {
                    return None;
                }
                Some(Kind {
                    label,
                    measure: measure(label, card(possible[v])),
                    probes: Vec::new(),
                })
            })
            .collect()
    });
    let mut optimism = [[0; 5]; N];
    for (values, domain) in optimism.iter_mut().zip(&domains) {
        let Some(extreme) = extrema(domain.iter().map(|kind| kind.measure)) else {
            return (false, false);
        };
        *values = extreme;
    }
    let mates: [Option<usize>; N] = std::array::from_fn(|v| interior_mate(graph, v));
    for (v, domain) in domains.iter_mut().enumerate() {
        for kind in domain {
            kind.probes = probes(graph, v, kind.label, &optimism, 0);
        }
    }
    loop {
        let forced_r: [bool; N] = std::array::from_fn(|v| domains[v].iter().all(|k| k.label == R));
        let possible_r: [bool; N] =
            std::array::from_fn(|v| domains[v].iter().any(|k| k.label == R));
        let mut changed = false;
        for v in 0..N {
            let old = domains[v].len();
            domains[v].retain(|kind| {
                if kind.label == R && members(graph[v]).all(|i| forced_r[i]) {
                    return mates[v].is_some_and(|mate| possible_r[mate]);
                }
                kind.label.0 == 6 || kind.probes.iter().any(|probe| probe.passes(&optimism))
            });
            if domains[v].len() != old {
                let Some(extreme) = extrema(domains[v].iter().map(|kind| kind.measure)) else {
                    return (false, false);
                };
                optimism[v] = extreme;
                changed = true;
            }
        }
        if !changed {
            if !domains[6..]
                .iter()
                .any(|domain| domain.iter().any(|k| k.label != R))
            {
                return (false, false);
            }
            let mut order: Vec<_> = (0..N).filter(|&v| domains[v].len() > 1).collect();
            order.sort_unstable_by_key(|&v| domains[v].len());
            let mut chosen =
                std::array::from_fn(|v| if domains[v].len() == 1 { 0 } else { usize::MAX });
            return (
                true,
                label_graph(
                    graph,
                    possible,
                    &domains,
                    &order,
                    &mut chosen,
                    &mut optimism,
                    &mates,
                ),
            );
        }
    }
}

fn multisets(options: &[u16]) -> Vec<[u16; 4]> {
    let mut selections = Vec::new();
    for (a, &x) in options.iter().enumerate() {
        for (b, &y) in options.iter().enumerate().skip(a) {
            for (c, &z) in options.iter().enumerate().skip(b) {
                for &w in &options[c..] {
                    selections.push([x, y, z, w]);
                }
            }
        }
    }
    selections
}

fn cuts() -> BTreeSet<([u16; 4], [u16; 4])> {
    let singles = multisets(&[1, 2, 4, 8]);
    let pairs = multisets(&[3, 5, 6, 9, 10, 12]);
    let permutations: Vec<_> = (0..256)
        .map(|code| std::array::from_fn::<_, 4, _>(|i| (code >> (2 * i)) & 3))
        .filter(|permutation| (0..4).all(|i| permutation.contains(&i)))
        .collect();
    let mut canonical = BTreeSet::new();
    for &a in &singles {
        for &b in &pairs {
            if !(0..4).all(|i| {
                a.iter()
                    .chain(&b)
                    .filter(|&&mask| mask & bit(i) != 0)
                    .count()
                    == 3
            }) {
                continue;
            }
            canonical.insert(
                permutations
                    .iter()
                    .map(|permutation| {
                        let apply =
                            |mask: u16| members(mask).map(|i| bit(permutation[i])).sum::<u16>();
                        let mut first = a.map(apply);
                        let mut second = b.map(apply);
                        first.sort_unstable();
                        second.sort_unstable();
                        (first, second)
                    })
                    .min()
                    .unwrap(),
            );
        }
    }
    canonical
}

fn main() {
    let cuts = cuts();
    assert_eq!(cuts.len(), 7);
    let mut total = 0;
    let mut survived = 0;
    let mut labeled = 0;
    for (single, double) in cuts {
        // The first six vertices are p, its four neighbors, and its distant mate q.
        let mut seed = [0; N];
        for i in 1..=4 {
            connect(&mut seed, 0, i);
        }
        let supports: [u16; 8] = std::array::from_fn(|i| {
            if i < 4 {
                (single[i] << 1) | bit(5)
            } else {
                double[i - 4] << 1
            }
        });
        for (i, &support) in supports.iter().enumerate() {
            for v in members(support) {
                connect(&mut seed, i + 6, v);
            }
        }
        let optional: Vec<_> = (0..8)
            .flat_map(|i| (i + 1..8).map(move |j| (i, j)))
            .filter(|&(i, j)| supports[i] & supports[j] == 0)
            .collect();
        let mut possible = seed;
        for &(i, j) in &optional {
            connect(&mut possible, i + 6, j + 6);
        }
        let count = 1 << optional.len();
        let mut kept = 0;
        let mut typed = 0;
        for mask in 0..count {
            let mut graph = seed;
            for (edge_index, &(i, j)) in optional.iter().enumerate() {
                if mask & (1 << edge_index) != 0 {
                    connect(&mut graph, i + 6, j + 6);
                }
            }
            let outcome = survives(&graph, &possible);
            kept += usize::from(outcome.0);
            typed += usize::from(outcome.1);
            if outcome.1 {
                assert_eq!(single, [1, 2, 4, 8]);
                assert_eq!(double, [3, 5, 10, 12]);
                assert!(matches!(mask, 0x1ff | 0x2ff | 0x3ff));
                println!("  bare edge mask {mask:#x}; optional edges {optional:?}");
            }
        }
        total += count;
        survived += kept;
        labeled += typed;
        println!("{single:?} {double:?}: {count} completions, {kept} domains, {typed} with a full labeling");
    }
    assert_eq!(total, 68608);
    assert_eq!(survived, 4669);
    assert_eq!(labeled, 3);
    println!("total: {total} completions, {survived} domains, {labeled} with a full labeling");
}
