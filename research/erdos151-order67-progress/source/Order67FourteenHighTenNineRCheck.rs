//! Necessary high-graph tests for nine boundary R=(9,5), with exactly one singleton support.
use std::env;

const R_COUNT: usize = 9;
const U_COUNT: usize = N - R_COUNT;
const N: usize = 14;
const ALL: u16 = (1 << N) - 1;
const FULL_U: u8 = (1 << U_COUNT) - 1;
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
            let mut degree = if q {
                8 + extra_count
            } else if b == 9 {
                11
            } else {
                13
            };
            if b == 8 && matches!(c, 4 | 5) {
                // Three nonbare low neighbors contain a nonadjacent pair.
                // Its append has at most four highs and centered excess six.
                degree = degree.min(size(ordinary[v]) + c + 2);
            }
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
    let mut seen = 0_u32;
    for (p, &mask) in support.iter().enumerate() {
        let support_bit = 1_u32 << mask;
        if seen & support_bit != 0 {
            continue;
        }
        seen |= support_bit;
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
        let upper = ALL ^ ((1 << R_COUNT) - 1);
        if members(upper).any(|removed| {
            let quartet = upper ^ bit(removed);
            members(quartet).all(|v| size(ordinary[v] & quartet) == 3)
        }) {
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Mode {
    Isolate,
    Path,
    Cycle,
    Tree([usize; 3]),
    CycleTail(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Part {
    mode: Mode,
    len: usize,
}

fn part_catalogue() -> Vec<Part> {
    let mut list = vec![Part {
        mode: Mode::Isolate,
        len: 1,
    }];
    list.extend((3..=R_COUNT).map(|len| Part {
        mode: Mode::Path,
        len,
    }));
    list.extend((4..=R_COUNT).map(|len| Part {
        mode: Mode::Cycle,
        len,
    }));
    list
}

fn partitions(
    left: usize,
    min_index: usize,
    available: &[Part],
    used: &mut Vec<Part>,
    out: &mut Vec<Vec<Part>>,
) {
    if left == 0 {
        out.push(used.clone());
        return;
    }
    for (i, &part) in available.iter().enumerate().skip(min_index) {
        if part.len > left {
            continue;
        }
        used.push(part);
        partitions(left - part.len, i, available, used, out);
        used.pop();
    }
}

fn canonical_component(part: Part, colors: &[u8]) -> Vec<u8> {
    if matches!(part.mode, Mode::Tree(_) | Mode::CycleTail(_)) {
        return colors.to_vec(); // No internal relabeling is used for the branch component.
    }
    if part.mode != Mode::Cycle {
        return colors.to_vec().min(colors.iter().rev().copied().collect());
    }
    let n = colors.len();
    (0..2 * n)
        .map(|offset| {
            (0..n)
                .map(|i| {
                    let step = if offset < n { i } else { n - i };
                    colors[(offset + step) % n]
                })
                .collect::<Vec<_>>()
        })
        .min()
        .unwrap()
}

fn options(part: Part) -> Vec<Vec<u8>> {
    if matches!(part.mode, Mode::Tree(_) | Mode::CycleTail(_)) {
        let graph = component_graph(part);
        fn branch_colors(
            graph: &Graph,
            len: usize,
            next: usize,
            assigned: &mut Vec<u8>,
            result: &mut Vec<Vec<u8>>,
        ) {
            if next == len {
                result.push(assigned.clone());
                return;
            }
            let degree = graph[next].count_ones();
            let forbidden =
                members(graph[next] & (bit(next) - 1)).fold(0, |mask, v| mask | assigned[v]);
            for color in 1..=FULL_U {
                if color.count_ones() != 4 - degree || forbidden & color != 0 {
                    continue;
                }
                assigned.push(color);
                branch_colors(graph, len, next + 1, assigned, result);
                assigned.pop();
            }
        }
        let mut result = Vec::new();
        branch_colors(&graph, part.len, 0, &mut Vec::new(), &mut result);
        return result;
    }
    if part.mode == Mode::Isolate {
        return (1..=FULL_U)
            .filter(|s| s.count_ones() == 4)
            .map(|s| vec![s])
            .collect();
    }
    let pair_count = if part.mode == Mode::Path {
        part.len - 2
    } else {
        part.len
    };
    let pairs: Vec<_> = (1..=FULL_U).filter(|s| s.count_ones() == 2).collect();
    fn extend(
        part: Part,
        pair_count: usize,
        pairs: &[u8],
        colored: &mut Vec<u8>,
        output: &mut Vec<Vec<u8>>,
    ) {
        if colored.len() == pair_count {
            if part.mode == Mode::Cycle && (colored[0] & colored[pair_count - 1]) != 0 {
                return;
            }
            let mut colors = colored.clone();
            if part.mode == Mode::Path {
                colors.insert(0, FULL_U ^ colored[0]);
                colors.push(FULL_U ^ colored[pair_count - 1]);
            }
            if colors == canonical_component(part, &colors) {
                output.push(colors);
            }
            return;
        }
        for &pair in pairs {
            if colored.last().is_some_and(|s| pair & s != 0) {
                continue;
            }
            colored.push(pair);
            extend(part, pair_count, pairs, colored, output);
            colored.pop();
        }
    }
    let mut result = Vec::new();
    extend(part, pair_count, &pairs, &mut Vec::new(), &mut result);
    result.sort_unstable();
    result
}

fn outside_maps() -> Vec<[u8; 32]> {
    (0..3125)
        .filter_map(|mut code| {
            let permutation: [usize; U_COUNT] = std::array::from_fn(|_| {
                let digit = code % U_COUNT;
                code /= U_COUNT;
                digit
            });
            if !(0..U_COUNT).all(|i| permutation.contains(&i)) {
                return None;
            }
            Some(std::array::from_fn(|mask| {
                (0..U_COUNT)
                    .filter(|&b| mask & (1 << b) != 0)
                    .map(|b| 1 << permutation[b])
                    .sum()
            }))
        })
        .collect()
}

fn canonical_outside(parts: &[Part], colors: &[&Vec<u8>], maps: &[[u8; 32]]) -> bool {
    !maps.iter().any(|map| {
        let mut transformed: Vec<_> = parts
            .iter()
            .zip(colors)
            .map(|(&part, seq)| {
                let moved: Vec<_> = seq.iter().map(|&s| map[s as usize]).collect();
                canonical_component(part, &moved)
            })
            .collect();
        let mut start = 0;
        while start < parts.len() {
            let size = &parts[start..]
                .iter()
                .take_while(|&&part| part == parts[start])
                .count();
            transformed[start..start + size].sort_unstable();
            start += size;
        }
        transformed.iter().cmp(colors.iter().copied()).is_lt()
    })
}

fn colorings<'a>(
    parts: &[Part],
    options: &'a [Vec<Vec<u8>>],
    at: usize,
    start: usize,
    chosen: &mut Vec<&'a Vec<u8>>,
    accept: &mut impl FnMut(&[&Vec<u8>]),
) {
    if at == parts.len() {
        accept(chosen);
        return;
    }
    for i in start..options[at].len() {
        chosen.push(&options[at][i]);
        let next = if parts.get(at + 1) == parts.get(at) {
            i
        } else {
            0
        };
        colorings(parts, options, at + 1, next, chosen, accept);
        chosen.pop();
    }
}

fn name(parts: &[Part]) -> String {
    parts
        .iter()
        .map(|p| match p.mode {
            Mode::Isolate => "i".to_owned(),
            Mode::Path => format!("p{}", p.len),
            Mode::Cycle => format!("c{}", p.len),
            Mode::Tree([a, b, c]) => format!("t{a}-{b}-{c}"),
            Mode::CycleTail(cycle) => format!("l{}-{}", cycle, p.len - cycle),
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn component_graph(part: Part) -> Graph {
    let mut graph = [0; N];
    match part.mode {
        Mode::Isolate => {}
        Mode::Path | Mode::Cycle => {
            for v in 0..part.len - 1 {
                join(&mut graph, v, v + 1);
            }
            if part.mode == Mode::Cycle {
                join(&mut graph, 0, part.len - 1);
            }
        }
        Mode::Tree(arms) => {
            let mut offset = 1;
            for arm in arms {
                join(&mut graph, 0, offset);
                for v in offset..offset + arm - 1 {
                    join(&mut graph, v, v + 1);
                }
                offset += arm;
            }
            assert_eq!(offset, part.len);
        }
        Mode::CycleTail(cycle) => {
            for v in 0..part.len - 1 {
                if v + 1 != cycle {
                    join(&mut graph, v, v + 1);
                }
            }
            join(&mut graph, 0, cycle - 1);
            join(&mut graph, 0, cycle);
        }
    }
    graph
}

fn rr_graph(parts: &[Part]) -> Graph {
    let mut graph = [0; N];
    let mut offset = 0;
    for &part in parts {
        let component = component_graph(part);
        for v in 0..part.len {
            graph[offset + v] = component[v] << offset;
        }
        offset += part.len;
    }
    graph
}

fn branch_catalogue() -> Vec<Part> {
    let mut list = Vec::new();
    for a in 1..R_COUNT {
        for b in a..R_COUNT {
            for c in b..R_COUNT {
                let len = 1 + a + b + c;
                if len <= R_COUNT {
                    list.push(Part {
                        mode: Mode::Tree([a, b, c]),
                        len,
                    });
                }
            }
        }
    }
    for cycle in 4..R_COUNT {
        for len in cycle + 1..=R_COUNT {
            list.push(Part {
                mode: Mode::CycleTail(cycle),
                len,
            });
        }
    }
    list
}

fn max_outside_pairs(support: &[u8; R_COUNT]) -> usize {
    (0..U_COUNT)
        .flat_map(|i| (i + 1..U_COUNT).map(move |j| (i, j)))
        .filter(|&(i, j)| {
            !support
                .iter()
                .any(|&s| s & ((1 << i) | (1 << j)) == ((1 << i) | (1 << j)))
        })
        .count()
}

#[derive(Debug, Default)]
struct Count {
    shapes: u64,
    labeled: u64,
    survivors: u64,
    outside_pairs: [u64; 11],
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let only = args.iter().find_map(|s| s.strip_prefix("--partition="));
    let ceiling = args
        .iter()
        .find_map(|s| s.strip_prefix("--max-outside-pairs="))
        .map(|s| s.parse::<usize>().unwrap())
        .unwrap_or(10);
    let census_only = args.iter().any(|s| s == "--census-only");
    let volume_only = args.iter().any(|s| s == "--volume-only");
    let maps = outside_maps();
    assert_eq!(maps.len(), 120);
    let mut lists = Vec::new();
    let one_singleton = args.iter().any(|s| s == "--one-singleton");
    let small_parts = part_catalogue();
    if one_singleton {
        for branch in branch_catalogue() {
            let mut remaining = Vec::new();
            partitions(
                R_COUNT - branch.len,
                0,
                &small_parts,
                &mut Vec::new(),
                &mut remaining,
            );
            for mut others in remaining {
                others.push(branch);
                lists.push(others);
            }
        }
    } else {
        partitions(R_COUNT, 0, &small_parts, &mut Vec::new(), &mut lists);
    }
    assert_eq!(lists.len(), if one_singleton { 46 } else { 29 });
    println!("{} component partitions", lists.len());
    let mut total = Count::default();
    for parts in lists {
        let label = name(&parts);
        if only.is_some_and(|s| s != label) {
            continue;
        }
        let choices: Vec<_> = parts.iter().copied().map(options).collect();
        let rr = rr_graph(&parts);
        let mut count = Count::default();
        colorings(&parts, &choices, 0, 0, &mut Vec::new(), &mut |colors| {
            if !canonical_outside(&parts, colors, &maps) {
                return;
            }
            let support: [u8; R_COUNT] = colors
                .iter()
                .flat_map(|v| v.iter().copied())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            let pairs = max_outside_pairs(&support);
            if pairs > ceiling {
                return;
            }
            count.shapes += 1;
            count.outside_pairs[pairs] += 1;
            if census_only {
                return;
            }
            for variant in variants(&support) {
                count.labeled += variant.labels.len() as u64;
                if volume_only {
                    continue;
                }
                let bare = std::array::from_fn(|i| variant.bare[i] | rr[i]);
                let ordinary = std::array::from_fn(|i| variant.ordinary[i] | rr[i]);
                for types in variant.labels {
                    if !(0..R_COUNT).all(|p| r_pass(&bare, &ordinary, &types, p)) {
                        continue;
                    }
                    count.survivors += 1;
                    if count.survivors <= 2 {
                        println!(
                            "survivor {label} {support:?} {bare:?} {ordinary:?} {:?}",
                            types[R_COUNT..]
                                .iter()
                                .map(|k| (k.b, k.c, k.degree))
                                .collect::<Vec<_>>()
                        );
                    }
                }
            }
        });
        println!("{label}: {count:?}");
        total.shapes += count.shapes;
        total.labeled += count.labeled;
        total.survivors += count.survivors;
        for i in 0..total.outside_pairs.len() {
            total.outside_pairs[i] += count.outside_pairs[i];
        }
    }
    println!("total: {total:?}");
    if only.is_none() && ceiling == 10 {
        assert_eq!(total.shapes, if one_singleton { 14_419 } else { 1_019 });
        if !census_only {
            assert_eq!(total.labeled, if one_singleton { 344_511 } else { 49_170 });
        }
        if !census_only && !volume_only {
            assert_eq!(total.survivors, 0);
        }
    }
}
