//! Necessary high-graph tests for eleven R=(9,5), no T=(9,6), all boundary.
use std::collections::BTreeSet;
use std::env;

const R_COUNT: usize = 11;
const N: usize = 14;
const ALL: u16 = (1 << N) - 1;
const SUPPORTS: [u8; 6] = [1, 2, 4, 3, 5, 6];
type Graph = [u16; N];

fn bit(i: usize) -> u16 {
    1 << i
}
fn size(set: u16) -> i16 {
    set.count_ones() as i16
}
fn members(mut set: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == 0 {
            return None;
        }
        let vertex = set.trailing_zeros() as usize;
        set &= set - 1;
        Some(vertex)
    })
}
fn join(graph: &mut Graph, x: usize, y: usize) {
    graph[x] |= bit(y);
    graph[y] |= bit(x);
}
fn independent(graph: &Graph, support: u16) -> bool {
    members(support).all(|v| graph[v] & support == 0)
}

#[derive(Clone, Copy, Debug)]
struct Kind {
    b: i16,
    c: i16,
    degree: i16,
    pure: bool,
}

const R_KIND: Kind = Kind {
    b: 9,
    c: 5,
    degree: 9,
    pure: true,
};

impl Kind {
    fn ordinary_cost(self) -> i16 {
        13 - self.degree + i16::from(self.pure)
    }
}

fn kinds(h_bare: i16, h_ord: i16) -> Vec<Kind> {
    (6..=9)
        .filter_map(|b| {
            let c = b - h_bare;
            let nonbare_high = h_ord - h_bare;
            if !(0..=6).contains(&c) || (b == 9 && c >= 5) {
                return None;
            }
            // There is no ordinary triangle on the highs. Any nonbare high
            // edge needs a low witness. A Q has only bare ordinary low edges.
            if ((b, c) == (8, 6) && nonbare_high != 0) || (b == 9 && nonbare_high >= 2) {
                return None;
            }
            let pure = (b, c) == (8, 6);
            let degree = match (b, c) {
                (9, _) => 11,
                (8, 6) => 8,
                _ => 13,
            };
            Some(Kind { b, c, degree, pure })
        })
        .collect()
}

fn pass(
    bare: &Graph,
    ordinary: &Graph,
    kinds: &[Kind; N],
    mark: usize,
    selected: u16,
    order: i16,
    r: i16,
) -> bool {
    let t = size(selected);
    if order - t < r || !independent(ordinary, selected) {
        return false;
    }
    let floor = if order == 9 { 52 } else { 63 };
    let ordinary_budget = if order == 9 { 19 } else { 36 };
    let mut b = 5 * (order - t);
    let mut deficit = 0;
    let mut ordinary_cost = 0;
    for v in members(selected) {
        b += kinds[v].b;
        deficit += 6 - kinds[v].c;
        ordinary_cost += kinds[v].ordinary_cost();
    }
    let mut excess = (size(bare[mark] & selected) + r - 2).max(0);
    let mut ordinary_excess = excess; // The mark R is pure.
    if b - excess < floor
        || deficit > 5 * order + 28 - t - r - floor
        || ordinary_cost + ordinary_excess > ordinary_budget
    {
        return false;
    }
    for v in members(ALL & !(selected | bit(mark))) {
        let crossing = size(bare[v] & selected);
        deficit += (2 - crossing).max(0);
        excess += (crossing - 2).max(0);
        ordinary_excess += (size(ordinary[v] & selected) - 2).max(0);
    }
    b - excess >= floor
        && deficit <= 5 * order + 28 - t - r - floor
        && ordinary_cost + ordinary_excess <= ordinary_budget
}

fn pair_mask(first: usize, second: usize) -> u16 {
    bit(first) | bit(second)
}

fn r_pass(bare: &Graph, ordinary: &Graph, kinds: &[Kind; N], mark: usize) -> bool {
    let old = bare[mark];
    let outside = ALL & !(old | bit(mark));
    let q = 58 - members(old).map(|v| kinds[v].degree).sum::<i16>();
    let baseline_high: i16 = members(old)
        .map(|v| if kinds[v].pure { 1 } else { 2 })
        .sum();
    if q <= 10 + baseline_high && pass(bare, ordinary, kinds, mark, old, 9, 5) {
        return true;
    }
    let mut high_capacity = baseline_high;
    let mut promotion = false;
    for pivot in members(old) {
        let kept = old ^ bit(pivot);
        let pool = outside & ordinary[pivot];
        let pair = members(pool).any(|x| {
            ordinary[x] & kept == 0
                && members(pool & !ordinary[x] & !((bit(x) << 1) - 1))
                    .any(|y| pass(bare, ordinary, kinds, mark, kept | pair_mask(x, y), 10, 5))
        });
        if pair {
            promotion = true;
            high_capacity += if kinds[pivot].pure { 1 } else { 3 };
        }
    }
    let low_pool = outside & members(old).fold(ALL, |pool, anchor| pool & !ordinary[anchor]);
    if q > 10 + high_capacity + size(low_pool) {
        return false;
    }
    let mut mix = 0;
    let mut high_pair = false;
    for x in members(low_pool) {
        if pass(bare, ordinary, kinds, mark, old | bit(x), 10, 4) {
            mix |= bit(x);
            promotion = true;
        }
        for y in members(low_pool & !ordinary[x] & !((bit(x) << 1) - 1)) {
            if pass(bare, ordinary, kinds, mark, old | pair_mask(x, y), 10, 4) {
                high_pair = true;
                promotion = true;
            }
        }
    }
    if !promotion {
        return false;
    }
    let gain = q - 10 - high_capacity;
    if gain > 0 && mix == 0 && gain > (3 * size(low_pool)) / 5 {
        return false;
    }
    gain <= 0 || mix != 0 || high_pair
}

fn split(total: usize) -> Vec<[usize; 3]> {
    let mut parts = Vec::new();
    for a in 0..=total {
        for b in 0..=total - a {
            parts.push([a, b, total - a - b]);
        }
    }
    parts
}

fn cases(pair_count: usize) -> BTreeSet<[usize; 6]> {
    let mut cases = BTreeSet::new();
    for singles in split(R_COUNT - pair_count) {
        for pairs in split(pair_count) {
            let row = [
                singles[0], singles[1], singles[2], pairs[0], pairs[1], pairs[2],
            ];
            if (0..3).any(|i| pairs[i] != 0 && singles[2 - i] < 2) {
                continue;
            }
            let canonical = (0..27)
                .filter_map(|i| {
                    let permutation = [i / 9, i / 3 % 3, i % 3];
                    if !(0..3).all(|j| permutation.contains(&j)) {
                        return None;
                    }
                    let mut transformed = [0; 6];
                    for (j, support) in SUPPORTS.iter().enumerate() {
                        let moved: u8 = (0..3)
                            .filter(|k| support & (1 << k) != 0)
                            .map(|k| 1 << permutation[k])
                            .sum();
                        let position = SUPPORTS.iter().position(|&mask| mask == moved).unwrap();
                        transformed[position] = row[j];
                    }
                    Some(transformed)
                })
                .min()
                .unwrap();
            cases.insert(canonical);
        }
    }
    cases
}

struct Variant {
    bare: Graph,
    ordinary: Graph,
    labels: Vec<[Kind; N]>,
}

fn variants(support: &[u8; R_COUNT]) -> Vec<Variant> {
    let mut fixed = [0; N];
    for (r, &mask) in support.iter().enumerate() {
        for i in 0..3 {
            if mask & (1 << i) != 0 {
                join(&mut fixed, r, R_COUNT + i);
            }
        }
    }
    let possible: Vec<_> = (R_COUNT..N)
        .flat_map(|x| (x + 1..N).map(move |y| (x, y)))
        .filter(|&(x, y)| fixed[x] & fixed[y] == 0)
        .collect();
    let mut variants = Vec::new();
    for mut pattern in 0..3_usize.pow(possible.len() as u32) {
        let mut bare = fixed;
        let mut ordinary = fixed;
        for &(x, y) in &possible {
            let state = pattern % 3;
            pattern /= 3;
            if state == 1 {
                join(&mut bare, x, y);
            }
            if state != 0 {
                join(&mut ordinary, x, y);
            }
        }
        let domains: [Vec<Kind>; 3] =
            std::array::from_fn(|i| kinds(size(bare[R_COUNT + i]), size(ordinary[R_COUNT + i])));
        let mut labels = Vec::new();
        for &x in &domains[0] {
            for &y in &domains[1] {
                for &z in &domains[2] {
                    let extra = [x, y, z];
                    let mut label = [R_KIND; N];
                    label[R_COUNT..].copy_from_slice(&extra);
                    labels.push(label);
                }
            }
        }
        if !labels.is_empty() {
            variants.push(Variant {
                bare,
                ordinary,
                labels,
            });
        }
    }
    variants
}

#[derive(Default, Debug)]
struct Count {
    shapes: u64,
    labeled: u64,
    survivors: u64,
}

fn select_groups(
    groups: &[Vec<usize>],
    group: usize,
    left: usize,
    chosen: u16,
    action: &mut impl FnMut(u16),
) {
    if left == 0 {
        action(chosen);
        return;
    }
    if group == groups.len() {
        return;
    }
    let others = groups[group + 1..].iter().map(Vec::len).sum::<usize>();
    let current = &groups[group];
    let mut chosen = chosen;
    for k in 0..=current.len().min(left) {
        if k != 0 {
            chosen |= bit(current[current.len() - k]);
        }
        if left - k <= others {
            select_groups(groups, group + 1, left - k, chosen, action);
        }
    }
}

fn prefix_ordered(support: &[u8; R_COUNT], graph: &Graph) -> bool {
    for row in 0..R_COUNT {
        let before = bit(row) - 1;
        for a in row + 1..R_COUNT {
            if graph[row] & bit(a) == 0 {
                continue;
            }
            for b in a + 1..R_COUNT {
                if (support[a], graph[a] & before) == (support[b], graph[b] & before)
                    && graph[row] & bit(b) == 0
                {
                    return false;
                }
            }
        }
    }
    true
}

fn graphs(
    support: &[u8; R_COUNT],
    graph: &mut Graph,
    rem: &mut [usize; R_COUNT],
    next: usize,
    leaf_order: bool,
    action: &mut impl FnMut(&Graph),
) {
    if next == R_COUNT {
        if !leaf_order || prefix_ordered(support, graph) {
            action(graph);
        }
        return;
    }
    let mut groups: Vec<(u8, u16, Vec<usize>)> = Vec::new();
    let before = bit(next) - 1;
    let eligible = |u: usize, v: usize| support[u] & support[v] == 0 && graph[u] & graph[v] == 0;
    for u in next..R_COUNT {
        if rem[u]
            > (next..R_COUNT)
                .filter(|&v| rem[v] > 0 && v != u && eligible(u, v))
                .count()
        {
            return;
        }
    }
    for v in next + 1..R_COUNT {
        if rem[v] == 0 || !eligible(next, v) {
            continue;
        }
        let signature = graph[v] & before;
        if let Some((_, _, group)) = groups
            .iter_mut()
            .find(|g| !leaf_order && (g.0, g.1) == (support[v], signature))
        {
            group.push(v);
        } else {
            groups.push((support[v], signature, vec![v]));
        }
    }
    let groups: Vec<_> = groups.into_iter().map(|(_, _, group)| group).collect();
    let degree = rem[next];
    // Equivalent future vertices may be permuted while earlier rows stay
    // fixed. In a lex-min completion a row selects a suffix of each group.
    select_groups(&groups, 0, degree, 0, &mut |edges| {
        if !independent(graph, edges) {
            return;
        }
        graph[next] |= edges;
        for v in members(edges) {
            graph[v] |= bit(next);
            rem[v] -= 1;
        }
        graphs(support, graph, rem, next + 1, leaf_order, action);
        for v in members(edges) {
            graph[v] ^= bit(next);
            rem[v] += 1;
        }
        graph[next] ^= edges;
    });
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let pair_count: usize = args.get(1).expect("specify 1, 3 or 5").parse().unwrap();
    assert!(matches!(pair_count, 1 | 3 | 5));
    let only = args
        .iter()
        .find_map(|s| s.strip_prefix("--case="))
        .map(|s| s.parse::<usize>().unwrap());
    let counts_only = args.iter().any(|s| s == "--counts-only");
    let leaf_order = args.iter().any(|s| s == "--leaf-order");
    let all_cases = cases(pair_count);
    let (expected_rows, expected_shapes, expected_labels) = match pair_count {
        1 => (25, 1500, 552402),
        3 => (33, 377, 90545),
        5 => (23, 18, 2736),
        _ => unreachable!(),
    };
    assert_eq!(all_cases.len(), expected_rows);
    println!("{} canonical support rows", all_cases.len());
    let mut total = Count::default();
    for (index, row) in all_cases.into_iter().enumerate() {
        if only.is_some_and(|i| i != index) {
            continue;
        }
        let support: [u8; R_COUNT] = row
            .iter()
            .zip(SUPPORTS)
            .flat_map(|(&n, s)| std::iter::repeat_n(s, n))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let mut rem = support.map(|s| 4 - s.count_ones() as usize);
        let variants = variants(&support);
        let mut counts = Count::default();
        graphs(
            &support,
            &mut [0; N],
            &mut rem,
            0,
            leaf_order,
            &mut |r_graph| {
                counts.shapes += 1;
                if counts_only {
                    return;
                }
                for variant in &variants {
                    let bare: Graph = std::array::from_fn(|v| variant.bare[v] | r_graph[v]);
                    let ordinary: Graph = std::array::from_fn(|v| variant.ordinary[v] | r_graph[v]);
                    for &label in &variant.labels {
                        counts.labeled += 1;
                        if !(0..R_COUNT).all(|mark| r_pass(&bare, &ordinary, &label, mark)) {
                            continue;
                        }
                        counts.survivors += 1;
                        if counts.survivors <= 2 {
                            println!(
                                "  survivor {:?} {:?} {:?}",
                                bare,
                                ordinary,
                                label[R_COUNT..]
                                    .iter()
                                    .map(|k| (k.b, k.c, k.degree))
                                    .collect::<Vec<_>>()
                            );
                        }
                    }
                }
            },
        );
        println!("row {index:02} {row:?}: {counts:?}");
        total.shapes += counts.shapes;
        total.labeled += counts.labeled;
        total.survivors += counts.survivors;
    }
    println!("m={pair_count}: {total:?}");
    if only.is_none() {
        assert_eq!(total.shapes, expected_shapes);
        if !counts_only {
            assert_eq!(total.labeled, expected_labels);
            assert_eq!(total.survivors, 0);
        }
    }
}
