//! Necessary high-graph tests for ten boundary R=(9,5), with a singleton support.
use std::collections::BTreeMap;
use std::env;

const R_COUNT: usize = 10;
const U_COUNT: usize = N - R_COUNT;
const N: usize = 14;
const ALL: u16 = (1 << N) - 1;
const SUPPORTS: [u8; 15] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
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

fn kinds(v: usize, bare: &Graph, ordinary: &Graph) -> Vec<Kind> {
    let h_bare = size(bare[v]);
    let extras = ordinary[v] & !bare[v];
    let extra_count = size(extras);
    (6..=9)
        .filter_map(|b| {
            let c = b - h_bare;
            if !(0..=6).contains(&c) || (b == 9 && c >= 5) {
                return None;
            }
            // Grade-nine ordinary extras form a clique of size at most two.
            if b == 9 && (extra_count > 2 || (extra_count == 2 && independent(ordinary, extras))) {
                return None;
            }
            // All ordinary low edges of Q are bare. Every high ordinary
            // extra needs a triangle witness among the highs, and Q has
            // at most two extras in total.
            let q = (b, c) == (8, 6);
            if q && (extra_count > 2 || members(extras).any(|u| ordinary[u] & extras == 0)) {
                return None;
            }
            let degree = if q {
                8 + extra_count
            } else if b == 9 {
                11
            } else {
                13
            };
            Some(Kind {
                b,
                c,
                degree,
                pure: q && extra_count == 0,
            })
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

type Row = [usize; 15];

fn signature(row: &Row) -> [usize; 4] {
    let mut counts = [0; 4];
    for (&n, support) in row.iter().zip(SUPPORTS) {
        counts[support.count_ones() as usize - 1] += n;
    }
    counts
}

fn cases() -> Vec<Row> {
    let maps: Vec<[usize; 15]> = (0..256)
        .filter_map(|p| {
            let permutation: [usize; 4] = std::array::from_fn(|i| (p >> (2 * i)) & 3);
            if !(0..4).all(|i| permutation.contains(&i)) {
                return None;
            }
            Some(SUPPORTS.map(|s| {
                (0..4)
                    .filter(|&i| s & (1 << i) != 0)
                    .map(|i| 1 << permutation[i])
                    .sum::<usize>()
                    - 1
            }))
        })
        .collect();
    fn choose(row: &mut Row, index: usize, left: usize, maps: &[[usize; 15]], rows: &mut Vec<Row>) {
        if index == row.len() {
            if left != 0 {
                return;
            }
            let sig = signature(row);
            if sig[0] == 0 || (sig[0] + sig[2]) % 2 != 0 {
                return;
            }
            for i in 0..4 {
                if row
                    .iter()
                    .zip(SUPPORTS)
                    .filter(|&(_, s)| s & (1 << i) != 0)
                    .map(|(n, _)| *n)
                    .sum::<usize>()
                    > 9
                {
                    return;
                }
            }
            for (i, &support) in SUPPORTS.iter().enumerate() {
                if row[i] == 0 {
                    continue;
                }
                let available = row
                    .iter()
                    .zip(SUPPORTS)
                    .filter(|&(_, t)| t & support == 0)
                    .map(|(n, _)| *n)
                    .sum::<usize>();
                if available < 4 - support.count_ones() as usize {
                    return;
                }
            }
            if maps.iter().any(|map| {
                let mut transformed = [0; 15];
                for i in 0..15 {
                    transformed[map[i]] = row[i];
                }
                transformed < *row
            }) {
                return;
            }
            rows.push(*row);
            return;
        }
        for n in 0..=left {
            row[index] = n;
            choose(row, index + 1, left - n, maps, rows);
        }
    }
    let mut rows = Vec::new();
    choose(&mut [0; 15], 0, R_COUNT, &maps, &mut rows);
    rows.sort_unstable_by_key(|r| (signature(r), *r));
    rows
}

struct Variant {
    bare: Graph,
    ordinary: Graph,
    labels: Vec<[Kind; N]>,
}

fn add_kind([b, deficit, cost]: [i16; 3], kind: Kind) -> [i16; 3] {
    [
        b + kind.b,
        deficit + 6 - kind.c,
        cost + kind.ordinary_cost(),
    ]
}

fn within([b, deficit, cost]: [i16; 3], [min_b, max_deficit, max_cost]: [i16; 3]) -> bool {
    b >= min_b && deficit <= max_deficit && cost <= max_cost
}

fn old_types(kinds: &[Kind; N], retained_u: u16, retained_r: i16) -> [i16; 3] {
    members(retained_u).fold([9 * retained_r, retained_r, 5 * retained_r], |cost, v| {
        add_kind(cost, kinds[v])
    })
}

fn type_pair(
    ordinary: &Graph,
    kinds: &[Kind; N],
    pool: u16,
    cost: [i16; 3],
    bound: [i16; 3],
) -> bool {
    if cost[1] > bound[1] || cost[2] > bound[2] || cost[0] + 18 < bound[0] {
        return false;
    }
    members(pool).any(|x| {
        let together = add_kind(cost, kinds[x]);
        members(pool & !ordinary[x] & !((bit(x) << 1) - 1))
            .any(|y| within(add_kind(together, kinds[y]), bound))
    })
}

fn support_types(ordinary: &Graph, kinds: &[Kind; N], support: &[u8; R_COUNT]) -> bool {
    // At this stage no R--R edge has been decided. Retained R anchors
    // contribute their exact types, but the candidate high pools ignore
    // all undecided R--R contacts and may include other old R anchors.
    let mut seen = 0_u16;
    for (p, &mask) in support.iter().enumerate() {
        if seen & bit(mask as usize) != 0 {
            continue;
        }
        seen |= bit(mask as usize);
        let old_u = (mask as u16) << R_COUNT;
        let old_r = 4 - size(old_u);
        let full = old_types(kinds, old_u, old_r);
        let capacity = 10 * old_r
            + members(old_u)
                .map(|v| kinds[v].degree + if kinds[v].pure { 1 } else { 2 })
                .sum::<i16>();
        if capacity >= 48 && within(full, [34, 12, 12]) {
            continue;
        }
        let outside = ALL & !(old_u | bit(p));
        let low_pool = members(old_u).fold(outside, |pool, v| pool & !ordinary[v]);
        if members(low_pool).any(|v| within(add_kind(full, kinds[v]), [44, 6, 30]))
            || type_pair(ordinary, kinds, low_pool, full, [49, 5, 30])
        {
            continue;
        }
        if old_r > 0
            && type_pair(
                ordinary,
                kinds,
                low_pool,
                old_types(kinds, old_u, old_r - 1),
                [44, 5, 30],
            )
        {
            continue;
        }
        if members(old_u).any(|pivot| {
            let kept = old_u ^ bit(pivot);
            let pool =
                members(kept).fold(outside & ordinary[pivot], |state, v| state & !ordinary[v]);
            type_pair(
                ordinary,
                kinds,
                pool,
                old_types(kinds, kept, old_r),
                [44, 5, 30],
            )
        }) {
            continue;
        }
        return false;
    }
    true
}

fn variants(support: &[u8; R_COUNT]) -> Vec<Variant> {
    let mut fixed = [0; N];
    for (r, &mask) in support.iter().enumerate() {
        for i in 0..U_COUNT {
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
        let mut edge_count = 0;
        for &(x, y) in &possible {
            let state = pattern % 3;
            pattern /= 3;
            if state == 1 {
                join(&mut bare, x, y);
            }
            if state != 0 {
                join(&mut ordinary, x, y);
                edge_count += 1;
            }
        }
        if edge_count == 6 {
            continue;
        } // Ordinary K4.
        let mut triangle_with_bare = false;
        for x in R_COUNT..N {
            for y in x + 1..N {
                if bare[x] & bit(y) != 0 && ordinary[x] & ordinary[y] != 0 {
                    triangle_with_bare = true;
                }
            }
        }
        if triangle_with_bare {
            continue;
        }
        let domains: [Vec<Kind>; U_COUNT] =
            std::array::from_fn(|i| kinds(R_COUNT + i, &bare, &ordinary));
        fn label(
            at: usize,
            domains: &[Vec<Kind>; U_COUNT],
            row: &mut [Kind; N],
            all: &mut Vec<[Kind; N]>,
        ) {
            if at == U_COUNT {
                all.push(*row);
                return;
            }
            for &k in &domains[at] {
                row[R_COUNT + at] = k;
                label(at + 1, domains, row, all);
            }
        }
        let mut labels = Vec::new();
        label(0, &domains, &mut [R_KIND; N], &mut labels);
        labels.retain(|kinds| support_types(&ordinary, kinds, support));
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
    let only = args
        .iter()
        .find_map(|s| s.strip_prefix("--row="))
        .map(|s| s.parse::<usize>().unwrap());
    let only_sig = args
        .iter()
        .find_map(|s| s.strip_prefix("--signature="))
        .map(|s| {
            let sig: [usize; 4] = s
                .split(',')
                .map(|x| x.parse::<usize>().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            sig
        });
    let census_only = args.iter().any(|s| s == "--census-only");
    let counts_only = args.iter().any(|s| s == "--counts-only");
    let volume_only = args.iter().any(|s| s == "--volume-only");
    let max_singletons = args
        .iter()
        .find_map(|s| s.strip_prefix("--max-singletons="))
        .map(|s| s.parse::<usize>().unwrap())
        .unwrap_or(R_COUNT);
    let leaf_order = args.iter().any(|s| s == "--leaf-order");
    let all_cases = cases();
    assert_eq!(all_cases.len(), 6256);
    println!("{} support rows", all_cases.len());
    let mut by_signature: BTreeMap<[usize; 4], (usize, Count)> = BTreeMap::new();
    let mut total = Count::default();
    for (index, row) in all_cases.into_iter().enumerate() {
        let sig = signature(&row);
        if only.is_some_and(|i| i != index)
            || only_sig.is_some_and(|s| s != sig)
            || sig[0] > max_singletons
        {
            continue;
        }
        let entry = by_signature.entry(sig).or_default();
        entry.0 += 1;
        if census_only {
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
        let variants = if counts_only {
            vec![]
        } else {
            variants(&support)
        };
        let mut count = Count::default();
        graphs(
            &support,
            &mut [0; N],
            &mut rem,
            0,
            leaf_order,
            &mut |r_graph| {
                count.shapes += 1;
                if counts_only {
                    return;
                }
                if volume_only {
                    count.labeled += variants
                        .iter()
                        .map(|variant| variant.labels.len() as u64)
                        .sum::<u64>();
                    return;
                }
                for variant in &variants {
                    let bare: Graph = std::array::from_fn(|v| variant.bare[v] | r_graph[v]);
                    let ordinary: Graph = std::array::from_fn(|v| variant.ordinary[v] | r_graph[v]);
                    for &label in &variant.labels {
                        count.labeled += 1;
                        if !(0..R_COUNT).all(|mark| r_pass(&bare, &ordinary, &label, mark)) {
                            continue;
                        }
                        count.survivors += 1;
                        if count.survivors <= 2 {
                            println!(
                                "row {index} survivor {bare:?} {ordinary:?} {:?}",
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
        entry.1.shapes += count.shapes;
        entry.1.labeled += count.labeled;
        entry.1.survivors += count.survivors;
        total.shapes += count.shapes;
        total.labeled += count.labeled;
        total.survivors += count.survivors;
        if only.is_some() || count.survivors != 0 {
            println!("row {index} {row:?}: {count:?}");
        }
    }
    for (sig, (rows, count)) in by_signature {
        println!("{sig:?}: {rows} rows, {count:?}");
    }
    println!("total: {total:?}");
    if only.is_none() && only_sig.is_none() && max_singletons == R_COUNT && !census_only {
        assert_eq!(total.shapes, 81_428);
        if !counts_only {
            assert_eq!(total.labeled, 50_050_115);
            assert_eq!(total.survivors, 0);
        }
    }
}
