//! Exact high-graph probes for seven boundary R vertices.
use std::env;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

const R_COUNT: usize = 7;
const U_COUNT: usize = N - R_COUNT;
const MAP_COUNT: usize = 5040;
const SUPPORT_COUNT: usize = 1 << U_COUNT;
const OUTSIDE_PAIRS: usize = U_COUNT * (U_COUNT - 1) / 2;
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

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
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

fn pass_with_upper(
    bare: &Graph,
    bare_upper: &Graph,
    ordinary: &Graph,
    kinds: &[Kind; N],
    mark: usize,
    selected: u16,
    order: i16,
    r: i16,
    mark_extra_low: i16,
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
    let mut ordinary_excess = (size(ordinary[mark] & selected) + r + mark_extra_low - 2).max(0);
    if b - excess < floor
        || deficit > 5 * order + 28 - t - r - floor
        || ordinary_cost + ordinary_excess > ordinary_budget
    {
        return false;
    }
    for v in members(ALL & !(selected | bit(mark))) {
        let crossing = size(bare[v] & selected);
        deficit += (2 - size(bare_upper[v] & selected)).max(0);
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

fn r_pass_with_upper(
    bare: &Graph,
    bare_upper: &Graph,
    ordinary: &Graph,
    kinds: &[Kind; N],
    mark: usize,
) -> bool {
    let old = bare[mark];
    let outside = ALL & !(old | bit(mark));
    let q = 58 - members(old).map(|v| kinds[v].degree).sum::<i16>();
    let baseline_high: i16 = members(old)
        .map(|v| if kinds[v].pure { 1 } else { 2 })
        .sum();
    if q <= 10 + baseline_high
        && pass_with_upper(bare, bare_upper, ordinary, kinds, mark, old, 9, 5, 0)
    {
        return true;
    }
    let mut high_capacity = baseline_high;
    let mut promotion = false;
    for pivot in members(old) {
        let kept = old ^ bit(pivot);
        let pool = outside & ordinary[pivot];
        let pair = members(pool).any(|x| {
            ordinary[x] & kept == 0
                && members(pool & !ordinary[x] & !((bit(x) << 1) - 1)).any(|y| {
                    pass_with_upper(
                        bare,
                        bare_upper,
                        ordinary,
                        kinds,
                        mark,
                        kept | pair_mask(x, y),
                        10,
                        5,
                        0,
                    )
                })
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
        if pass_with_upper(
            bare,
            bare_upper,
            ordinary,
            kinds,
            mark,
            old | bit(x),
            10,
            4,
            0,
        ) {
            mix |= bit(x);
            promotion = true;
        }
        for y in members(low_pool & !ordinary[x] & !((bit(x) << 1) - 1)) {
            if pass_with_upper(
                bare,
                bare_upper,
                ordinary,
                kinds,
                mark,
                old | pair_mask(x, y),
                10,
                4,
                0,
            ) {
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

fn pass(
    bare: &Graph,
    ordinary: &Graph,
    kinds: &[Kind; N],
    mark: usize,
    selected: u16,
    order: i16,
    retained_low: i16,
    extra_ordinary_low: i16,
) -> bool {
    pass_with_upper(
        bare,
        bare,
        ordinary,
        kinds,
        mark,
        selected,
        order,
        retained_low,
        extra_ordinary_low,
    )
}

fn r_pass(bare: &Graph, ordinary: &Graph, kinds: &[Kind; N], mark: usize) -> bool {
    r_pass_with_upper(bare, bare, ordinary, kinds, mark)
}

struct Variant {
    bare: Graph,
    ordinary: Graph,
    labels: Rc<Vec<[Kind; N]>>,
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
struct Role {
    outside: usize,
    r_count: i16,
    bound: [i16; 3],
    local: bool,
}

fn role(selected: u16, t: i16, bound: [i16; 3], local: bool) -> Role {
    let outside = usize::from(selected >> R_COUNT);
    Role {
        outside,
        r_count: t - outside.count_ones() as i16,
        bound,
        local,
    }
}

fn add_pair_roles(
    ordinary: &Graph,
    retained: u16,
    pool: u16,
    t: i16,
    bound: [i16; 3],
    out: &mut BTreeSet<Role>,
) {
    for x in members(pool) {
        for y in members(pool & !ordinary[x] & !((bit(x) << 1) - 1)) {
            out.insert(role(retained | pair_mask(x, y), t, bound, false));
        }
    }
}

fn support_templates(ordinary: &Graph, support: &[u8; R_COUNT]) -> Vec<Vec<Role>> {
    // No R--R edge has been decided; prospective new R anchors may
    // include old R anchors or have unresolved edges between them.
    let mut seen = 0_u128;
    let mut result = Vec::new();
    for (p, &mask) in support.iter().enumerate() {
        if seen & (1 << mask) != 0 {
            continue;
        }
        seen |= 1 << mask;
        let old_u = (mask as u16) << R_COUNT;
        let full = ALL & !(old_u | bit(p));
        let low_pool = members(old_u).fold(full, |pool, v| pool & !ordinary[v]);
        let mut roles = BTreeSet::from([role(old_u, 4, [34, 12, 12], true)]);
        for v in members(low_pool) {
            roles.insert(role(old_u | bit(v), 5, [44, 6, 30], false));
        }
        add_pair_roles(ordinary, old_u, low_pool, 6, [49, 5, 30], &mut roles);
        if size(old_u) < 4 {
            add_pair_roles(ordinary, old_u, low_pool, 5, [44, 5, 30], &mut roles);
        }
        for pivot in members(old_u) {
            let kept = old_u ^ bit(pivot);
            let pool = members(kept).fold(full & ordinary[pivot], |state, v| state & !ordinary[v]);
            add_pair_roles(ordinary, kept, pool, 5, [44, 5, 30], &mut roles);
        }
        result.push(roles.into_iter().collect());
    }
    result
}

type Metrics = [i16; 4];

fn metrics(kind: Kind) -> Metrics {
    [
        kind.b,
        6 - kind.c,
        kind.ordinary_cost(),
        kind.degree + if kind.pure { 1 } else { 2 },
    ]
}

fn optimistic(kinds: &[Kind]) -> Metrics {
    kinds
        .iter()
        .copied()
        .map(metrics)
        .reduce(|a, b| {
            [
                a[0].max(b[0]),
                a[1].min(b[1]),
                a[2].min(b[2]),
                a[3].max(b[3]),
            ]
        })
        .unwrap()
}

fn support_types(templates: &[Vec<Role>], rows: &[Metrics; U_COUNT]) -> bool {
    let mut sums = [[0_i16; 4]; SUPPORT_COUNT];
    for mask in 1_usize..SUPPORT_COUNT {
        let bit = mask.trailing_zeros() as usize;
        let k = rows[bit];
        let previous = sums[mask & (mask - 1)];
        sums[mask] = [
            previous[0] + k[0],
            previous[1] + k[1],
            previous[2] + k[2],
            previous[3] + k[3],
        ];
    }
    templates.iter().all(|roles| {
        roles.iter().any(|r| {
            let [b, d, c, q] = sums[r.outside];
            let [lo_b, hi_d, hi_c] = r.bound;
            b + 9 * r.r_count >= lo_b
                && d + r.r_count <= hi_d
                && c + 5 * r.r_count <= hi_c
                && (!r.local || q + 10 * r.r_count >= 48)
        })
    })
}

fn incidence(support: &[u8; R_COUNT]) -> Graph {
    let mut fixed = [0; N];
    for (r, &mask) in support.iter().enumerate() {
        for i in 0..U_COUNT {
            if mask & (1 << i) != 0 {
                join(&mut fixed, r, R_COUNT + i);
            }
        }
    }
    fixed
}

fn label(
    at: usize,
    domains: &[Vec<Kind>; U_COUNT],
    row: &mut [Kind; N],
    templates: &[Vec<Role>],
    possible: &mut [Metrics; U_COUNT],
    out: &mut Vec<[Kind; N]>,
) {
    if !support_types(templates, possible) {
        return;
    }
    if at == U_COUNT {
        out.push(*row);
        return;
    }
    let old = possible[at];
    for &kind in &domains[at] {
        row[R_COUNT + at] = kind;
        possible[at] = metrics(kind);
        label(at + 1, domains, row, templates, possible, out);
    }
    possible[at] = old;
}

fn edge_members(mut set: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == 0 {
            return None;
        }
        let edge = set.trailing_zeros() as usize;
        set &= set - 1;
        Some(edge)
    })
}

fn image_of_edges(mask: u32, mapping: &[u32; OUTSIDE_PAIRS]) -> u32 {
    edge_members(mask).map(|i| mapping[i]).sum()
}

fn compatible_edge_maps(
    support: &[u8; R_COUNT],
    automorphisms: &[Vec<usize>],
    maps: &[[u8; SUPPORT_COUNT]],
    possible: &[(usize, usize)],
) -> Vec<[u32; OUTSIDE_PAIRS]> {
    let mut result = BTreeSet::new();
    for map in maps {
        let extends_to_cut = automorphisms.iter().any(|automorphism| {
            (0..R_COUNT).all(|r| map[support[r] as usize] == support[automorphism[r]])
        });
        if !extends_to_cut {
            continue;
        }
        let permute = |v: usize| R_COUNT + map[1 << (v - R_COUNT)].trailing_zeros() as usize;
        let mut img = [0; OUTSIDE_PAIRS];
        for (i, &(x, y)) in possible.iter().enumerate() {
            let (u, v) = (permute(x), permute(y));
            let j = possible.binary_search(&(u.min(v), u.max(v))).unwrap();
            img[i] = 1_u32 << j;
        }
        result.insert(img);
    }
    assert!(!result.is_empty());
    result.into_iter().collect()
}

fn variants(
    support: &[u8; R_COUNT],
    rr: &Graph,
    count: &mut Count,
    automorphisms: &[Vec<usize>],
    maps: &[[u8; SUPPORT_COUNT]],
) -> Vec<Variant> {
    let fixed = incidence(support);
    let possible: Vec<_> = (R_COUNT..N)
        .flat_map(|x| (x + 1..N).map(move |y| (x, y)))
        .filter(|&(x, y)| fixed[x] & fixed[y] == 0)
        .collect();
    let edge_maps = compatible_edge_maps(support, automorphisms, maps, &possible);
    let mut variants = Vec::new();
    for present in 0..1_u32 << possible.len() {
        if edge_maps
            .iter()
            .any(|map| image_of_edges(present, map) < present)
        {
            continue;
        }
        let stabilizer: Vec<_> = edge_maps
            .iter()
            .filter(|map| image_of_edges(present, map) == present)
            .collect();
        let mut ordinary = fixed;
        for i in edge_members(present) {
            let (x, y) = possible[i];
            join(&mut ordinary, x, y);
        }
        let outer = ALL ^ ((1 << R_COUNT) - 1);
        if members(outer).any(|u| {
            members(ordinary[u] & outer & !((bit(u) << 1) - 1)).any(|v| {
                let common = ordinary[u] & ordinary[v] & outer & !((bit(v) << 1) - 1);
                members(common).any(|w| ordinary[w] & common != 0)
            })
        }) {
            continue;
        }
        // A possible bare outside edge lies in no ordinary high triangle.
        let bare_eligible = edge_members(present)
            .filter(|&i| {
                let (x, y) = possible[i];
                ordinary[x] & ordinary[y] == 0
            })
            .map(|i| 1_u32 << i)
            .sum::<u32>();
        count.ordinary_states += 1;
        let lower_bare: Graph = std::array::from_fn(|i| fixed[i] | rr[i]);
        let full_ordinary = std::array::from_fn(|i| ordinary[i] | rr[i]);
        let mut upper_bare = lower_bare;
        for i in edge_members(bare_eligible) {
            let (u, v) = possible[i];
            join(&mut upper_bare, u, v);
        }
        let mut optimistic_kinds = [R_KIND; N];
        for u in R_COUNT..N {
            let initial = size(lower_bare[u]);
            let upper = size(upper_bare[u]);
            let maximum_grade = (upper + 6).min(9);
            let maximum_low = (8 - initial).min(6).max((9 - initial).min(4));
            optimistic_kinds[u] = Kind {
                b: maximum_grade,
                c: maximum_low,
                degree: 13,
                pure: false,
            };
        }
        if !(0..R_COUNT).all(|p| {
            r_pass_with_upper(
                &lower_bare,
                &upper_bare,
                &full_ordinary,
                &optimistic_kinds,
                p,
            )
        }) {
            count.ordinary_rejects += 1;
            continue;
        }
        let templates = support_templates(&ordinary, support);
        let mut labels_by_domain = BTreeMap::new();
        let mut chosen = bare_eligible;
        loop {
            if stabilizer
                .iter()
                .any(|map| image_of_edges(chosen, map) < chosen)
            {
                if chosen == 0 {
                    break;
                }
                chosen = (chosen - 1) & bare_eligible;
                continue;
            }
            let mut bare = fixed;
            for i in edge_members(chosen) {
                let (x, y) = possible[i];
                join(&mut bare, x, y);
            }
            count.high_states += 1;
            let domains: [Vec<Kind>; U_COUNT] =
                std::array::from_fn(|i| kinds(R_COUNT + i, &bare, &ordinary));
            let feasible = domains.iter().all(|row| !row.is_empty()) && {
                let mut optimistic = [R_KIND; N];
                for (i, row) in domains.iter().enumerate() {
                    optimistic[R_COUNT + i] = Kind {
                        b: row.iter().map(|k| k.b).max().unwrap(),
                        c: row.iter().map(|k| k.c).max().unwrap(),
                        degree: row.iter().map(|k| k.degree).max().unwrap(),
                        pure: false, // Higher capacity and lower cost than a pure type.
                    };
                }
                let full_bare = std::array::from_fn(|i| bare[i] | rr[i]);
                let full_ordinary = std::array::from_fn(|i| ordinary[i] | rr[i]);
                (0..R_COUNT).all(|p| r_pass(&full_bare, &full_ordinary, &optimistic, p))
            };
            if !feasible {
                count.optimistic_rejects += 1;
                if chosen == 0 {
                    break;
                }
                chosen = (chosen - 1) & bare_eligible;
                continue;
            }
            let labels = labels_by_domain.entry(domains.clone()).or_insert_with(|| {
                let mut labels = Vec::new();
                if domains.iter().all(|domain| !domain.is_empty()) {
                    let mut possible = std::array::from_fn(|i| optimistic(&domains[i]));
                    label(
                        0,
                        &domains,
                        &mut [R_KIND; N],
                        &templates,
                        &mut possible,
                        &mut labels,
                    );
                }
                Rc::new(labels)
            });
            if !labels.is_empty() {
                variants.push(Variant {
                    bare,
                    ordinary,
                    labels: Rc::clone(labels),
                });
            }
            if chosen == 0 {
                break;
            }
            chosen = (chosen - 1) & bare_eligible;
        }
    }
    variants
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Part {
    len: usize,
    code: u64,
}

fn encoded(graph: &Graph, order: &[usize]) -> u64 {
    let mut code = 0;
    for (i, &u) in order.iter().enumerate() {
        for &v in &order[i + 1..] {
            code = (code << 1) | u64::from(graph[u] & bit(v) != 0);
        }
    }
    code
}

fn decode(len: usize, mut code: u64) -> Graph {
    let mut graph = [0; N];
    for u in (0..len).rev() {
        for v in (u + 1..len).rev() {
            if code & 1 != 0 {
                join(&mut graph, u, v);
            }
            code >>= 1;
        }
    }
    graph
}

fn canon(graph: &Graph, len: usize) -> u64 {
    fn refine(graph: &Graph, mut cells: Vec<u16>) -> Vec<u16> {
        loop {
            let mut refined = Vec::new();
            for &cell in &cells {
                let mut by_signature = BTreeMap::<u32, u16>::new();
                for v in members(cell) {
                    let key = cells.iter().fold(0, |acc, &other| {
                        (acc << 2) | (graph[v] & other).count_ones()
                    });
                    *by_signature.entry(key).or_default() |= bit(v);
                }
                refined.extend(by_signature.into_values());
            }
            if refined.len() == cells.len() {
                return refined;
            }
            cells = refined;
        }
    }
    fn individualize(graph: &Graph, cells: Vec<u16>) -> u64 {
        let cells = refine(graph, cells);
        let Some(at) = cells.iter().position(|&cell| size(cell) > 1) else {
            let order: Vec<_> = cells.iter().map(|c| c.trailing_zeros() as usize).collect();
            return encoded(graph, &order);
        };
        let mut best = u64::MAX;
        let mut tried = 0;
        for v in members(cells[at]) {
            // Interchanging twin vertices fixes the graph and respects all
            // other cells, so one representative suffices in this branch.
            if members(tried).any(|w| (graph[v] ^ graph[w]) & !(bit(v) | bit(w)) == 0) {
                continue;
            }
            tried |= bit(v);
            let mut next = cells.clone();
            next[at] ^= bit(v);
            next.insert(at, bit(v));
            best = best.min(individualize(graph, next));
        }
        best
    }
    let mut degree_cells = [0_u16; 4];
    for v in 0..len {
        degree_cells[size(graph[v]) as usize] |= bit(v);
    }
    individualize(
        graph,
        degree_cells.into_iter().filter(|&mask| mask != 0).collect(),
    )
}

fn components(graph: &Graph, len: usize) -> Vec<Part> {
    let mut remaining = (1_u16 << len) - 1;
    let mut parts = Vec::new();
    while remaining != 0 {
        let mut todo = remaining & remaining.wrapping_neg();
        let mut found = 0;
        while todo != 0 {
            let v = todo.trailing_zeros() as usize;
            todo ^= bit(v);
            found |= bit(v);
            todo |= graph[v] & !found;
        }
        remaining &= !found;
        let ids: Vec<_> = members(found).collect();
        let mut local = [0; N];
        for (a, &u) in ids.iter().enumerate() {
            for (b, &v) in ids.iter().enumerate().skip(a + 1) {
                if graph[u] & bit(v) != 0 {
                    join(&mut local, a, b);
                }
            }
        }
        parts.push(Part {
            len: ids.len(),
            code: canon(&local, ids.len()),
        });
    }
    parts.sort_unstable();
    parts
}

fn uncolored(singletons: usize) -> Vec<Vec<Part>> {
    let mut level = BTreeSet::from([0_u64]);
    for len in 0..R_COUNT {
        let mut next = BTreeSet::new();
        for code in level {
            let graph = decode(len, code);
            let eligible = (0..len)
                .filter(|&v| size(graph[v]) < 3)
                .map(bit)
                .sum::<u16>();
            let mut neighbors = eligible;
            loop {
                if size(neighbors) <= 3 && independent(&graph, neighbors) {
                    let mut enlarged = graph;
                    for v in members(neighbors) {
                        join(&mut enlarged, v, len);
                    }
                    let branches = enlarged[..=len].iter().filter(|&&s| size(s) == 3).count();
                    if branches <= singletons {
                        next.insert(canon(&enlarged, len + 1));
                    }
                }
                if neighbors == 0 {
                    break;
                }
                neighbors = (neighbors - 1) & eligible;
            }
        }
        level = next;
        println!("uncolored partial order {}: {}", len + 1, level.len());
    }
    level
        .into_iter()
        .filter_map(|code| {
            let graph = decode(R_COUNT, code);
            if graph[..R_COUNT].iter().filter(|&&s| size(s) == 3).count() != singletons {
                return None;
            }
            Some(components(&graph, R_COUNT))
        })
        .collect()
}

fn outside_maps() -> Vec<[u8; SUPPORT_COUNT]> {
    (0..U_COUNT.pow(U_COUNT as u32))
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

fn automorphisms(graph: &Graph, len: usize) -> Vec<Vec<usize>> {
    fn build(
        graph: &Graph,
        len: usize,
        used: u16,
        current: &mut Vec<usize>,
        result: &mut Vec<Vec<usize>>,
    ) {
        let next = current.len();
        if next == len {
            result.push(current.clone());
            return;
        }
        for v in 0..len {
            if used & bit(v) != 0 || size(graph[v]) != size(graph[next]) {
                continue;
            }
            if current
                .iter()
                .enumerate()
                .any(|(i, &w)| (graph[next] & bit(i) != 0) != (graph[v] & bit(w) != 0))
            {
                continue;
            }
            current.push(v);
            build(graph, len, used | bit(v), current, result);
            current.pop();
        }
    }
    let mut result = Vec::new();
    build(graph, len, 0, &mut Vec::new(), &mut result);
    result
}

struct Colour {
    word: Vec<u8>,
    code: u64,
    orbit: Option<(Rc<Vec<u64>>, usize)>,
}

fn compositions(maps: &[[u8; SUPPORT_COUNT]]) -> Vec<[u16; MAP_COUNT]> {
    let encode = |map: [u8; U_COUNT]| -> usize {
        map.iter()
            .enumerate()
            .map(|(v, &x)| (x as usize) << (3 * v))
            .sum()
    };
    let coordinate_maps: Vec<[u8; U_COUNT]> = maps
        .iter()
        .map(|map| std::array::from_fn(|v| map[1 << v].trailing_zeros() as u8))
        .collect();
    let mut indexes = vec![u16::MAX; 1 << (3 * U_COUNT)];
    for (i, &map) in coordinate_maps.iter().enumerate() {
        indexes[encode(map)] = i as u16;
    }
    coordinate_maps
        .iter()
        .map(|outer| {
            std::array::from_fn(|inner| {
                let code = encode(std::array::from_fn(|v| {
                    outer[coordinate_maps[inner][v] as usize]
                }));
                let i = indexes[code];
                debug_assert!(i != u16::MAX);
                i
            })
        })
        .collect()
}

fn options(part: Part, maps: &[[u8; SUPPORT_COUNT]], first_only: bool) -> Vec<Colour> {
    let graph = component_graph(part);
    let autos = automorphisms(&graph, part.len);
    fn encode(word: impl Iterator<Item = u8>) -> u64 {
        word.fold(0, |code, mask| (code << U_COUNT) | u64::from(mask))
    }
    fn build(
        graph: &Graph,
        len: usize,
        assigned: &mut Vec<u8>,
        autos: &[Vec<usize>],
        first_only: bool,
        out: &mut Vec<Colour>,
    ) {
        let next = assigned.len();
        if next == len {
            let code = encode(assigned.iter().copied());
            if autos
                .iter()
                .any(|p| encode(p.iter().map(|&i| assigned[i])) < code)
            {
                return;
            }
            out.push(Colour {
                word: assigned.clone(),
                code,
                orbit: None,
            });
            return;
        }
        let forbidden =
            members(graph[next] & (bit(next) - 1)).fold(0, |mask, v| mask | assigned[v]);
        let needed = 4 - graph[next].count_ones();
        for color in 1..=FULL_U {
            if color.count_ones() != needed || forbidden & color != 0 {
                continue;
            }
            // At the first component, swapping two outside coordinates
            // with identical earlier memberships preserves all earlier words.
            if first_only
                && (0..U_COUNT).any(|a| {
                    color & (1 << a) == 0
                        && (a + 1..U_COUNT).any(|b| {
                            color & (1 << b) != 0
                                && assigned.iter().all(|s| ((s >> a) ^ (s >> b)) & 1 == 0)
                        })
                })
            {
                continue;
            }
            assigned.push(color);
            build(graph, len, assigned, autos, first_only, out);
            assigned.pop();
        }
    }
    let mut result = Vec::new();
    build(
        &graph,
        part.len,
        &mut Vec::new(),
        &autos,
        first_only,
        &mut result,
    );
    result.sort_unstable_by_key(|c| c.code);
    let images = |word: &[u8]| -> Rc<Vec<u64>> {
        Rc::new(
            maps.iter()
                .map(|map| {
                    autos
                        .iter()
                        .map(|p| encode(p.iter().map(|&i| map[word[i] as usize])))
                        .min()
                        .unwrap()
                })
                .collect(),
        )
    };
    if first_only {
        let identity = maps
            .iter()
            .position(|m| (0..U_COUNT).all(|i| m[1 << i] == 1 << i))
            .unwrap();
        result.retain_mut(|color| {
            let candidate_images = images(&color.word);
            if candidate_images.iter().any(|&image| image < color.code) {
                return false;
            }
            color.orbit = Some((candidate_images, identity));
            true
        });
    } else {
        // Outside permutations commute with internal graph automorphisms.
        // One image vector serves the full normalized outside orbit.
        for i in 0..result.len() {
            if result[i].orbit.is_some() {
                continue;
            }
            let candidate_images = images(&result[i].word);
            for p in 0..MAP_COUNT {
                let at = result
                    .binary_search_by_key(&candidate_images[p], |c| c.code)
                    .unwrap();
                if result[at].orbit.is_none() {
                    result[at].orbit = Some((candidate_images.clone(), p));
                }
            }
        }
    }
    result
}

fn compare_prefix(
    parts: &[Part],
    colors: &[&Colour],
    composition: &[u16; MAP_COUNT],
) -> std::cmp::Ordering {
    let len = colors.len();
    let mut moved = [0; R_COUNT];
    for (i, c) in colors.iter().enumerate() {
        let (images, shift) = c.orbit.as_ref().unwrap();
        moved[i] = images[composition[*shift] as usize];
    }
    let mut start = 0;
    while start < len {
        let end = start
            + parts[start..len]
                .iter()
                .take_while(|&&p| p == parts[start])
                .count();
        moved[start..end].sort_unstable();
        start = end;
    }
    moved[..len]
        .iter()
        .copied()
        .cmp(colors.iter().map(|c| c.code))
}

fn colorings<'a>(
    parts: &[Part],
    all_options: &[&'a Vec<Colour>],
    next: usize,
    start: usize,
    assigned: &mut Vec<&'a Colour>,
    products: &[[u16; MAP_COUNT]],
    active: &[usize],
    local_isolates: bool,
    accept: &mut impl FnMut(&[&Colour]),
) {
    if next == parts.len() {
        accept(assigned);
        return;
    }
    for i in start..all_options[next].len() {
        assigned.push(&all_options[next][i]);
        let start_next = if parts.get(next + 1) == parts.get(next) {
            i
        } else {
            0
        };
        let admissible = !local_isolates
            || parts[..assigned.len()]
                .iter()
                .enumerate()
                .filter(|(_, part)| part.len == 1)
                .all(|(i, _)| {
                    let root = assigned[i].word[0];
                    assigned
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .flat_map(|(_, candidate)| candidate.word.iter())
                        .map(|other| (root & other).count_ones().saturating_sub(2))
                        .sum::<u32>()
                        <= 2
                });
        if admissible {
            let next_group = next + 1 < parts.len() && parts[next + 1] != parts[next];
            let mut stabilizer = Vec::new();
            let is_minimum = active.iter().all(|&i| {
                let comparison = compare_prefix(parts, assigned, &products[i]);
                if next_group && comparison.is_eq() {
                    stabilizer.push(i);
                }
                comparison.is_ge()
            });
            if is_minimum {
                // Later groups cannot reorder a completed equal-component group.
                // A permutation that already made that group larger can be dropped.
                let next_maps = if next_group { &stabilizer } else { active };
                colorings(
                    parts,
                    all_options,
                    next + 1,
                    start_next,
                    assigned,
                    products,
                    next_maps,
                    local_isolates,
                    accept,
                );
            }
        }
        assigned.pop();
    }
}

fn component_graph(part: Part) -> Graph {
    decode(part.len, part.code)
}
fn rr_graph(parts: &[Part]) -> Graph {
    let mut graph = [0; N];
    let mut offset = 0;
    for &part in parts {
        let local = component_graph(part);
        for v in 0..part.len {
            graph[offset + v] = local[v] << offset;
        }
        offset += part.len;
    }
    graph
}

fn grade_nine_append(bare: &Graph, ordinary: &Graph, types: &[Kind; N], mark: usize) -> bool {
    let old = bare[mark];
    let already_high = ordinary[mark] & !old;
    let retained_lows = types[mark].c;
    members(already_high).all(|extra| {
        pass(
            bare,
            ordinary,
            types,
            mark,
            old | bit(extra),
            10,
            retained_lows,
            0,
        )
    }) && (size(already_high) == 2 || pass(bare, ordinary, types, mark, old, 10, retained_lows, 1))
}

fn choose_grade_nine_purity(
    bare: &Graph,
    ordinary: &Graph,
    types: &mut [Kind; N],
    next: usize,
) -> bool {
    if next == N {
        return (0..R_COUNT).all(|mark| r_pass(bare, ordinary, types, mark))
            && (R_COUNT..N).all(|mark| {
                types[mark].b != 9
                    || types[mark].pure
                    || grade_nine_append(bare, ordinary, types, mark)
            });
    }
    if types[next].b != 9 {
        return choose_grade_nine_purity(bare, ordinary, types, next + 1);
    }
    let original = types[next]; // Degree 11 when the nonbare pair exists.
    if ordinary[next] == bare[next] {
        types[next].degree = 9;
        types[next].pure = true;
        if choose_grade_nine_purity(bare, ordinary, types, next + 1) {
            types[next] = original;
            return true;
        }
        types[next] = original;
    }
    choose_grade_nine_purity(bare, ordinary, types, next + 1)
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
    ordinary_states: u64,
    ordinary_rejects: u64,
    high_states: u64,
    optimistic_rejects: u64,
    labeled: u64,
    r_only: u64,
    survivors: u64,
    outside_pairs: [u64; OUTSIDE_PAIRS + 1],
}

fn name(parts: &[Part]) -> String {
    parts
        .iter()
        .map(|p| format!("n{}-{:x}", p.len, p.code))
        .collect::<Vec<_>>()
        .join(",")
}
fn connected_one_isolate_profiles(
    part: Part,
    maps: &[[u8; SUPPORT_COUNT]],
    accept: &mut impl FnMut([u8; R_COUNT]),
) {
    const ISOLATE: u8 = 15;
    let graph = component_graph(part);
    let autos = automorphisms(&graph, part.len);
    let stabilizer: Vec<_> = maps
        .iter()
        .filter(|map| map[ISOLATE as usize] == ISOLATE)
        .collect();
    assert_eq!(stabilizer.len(), 4 * 3 * 2 * 3 * 2);

    fn extend(
        graph: &Graph,
        autos: &[Vec<usize>],
        stabilizer: &[&[u8; SUPPORT_COUNT]],
        part: Part,
        assigned: &mut Vec<u8>,
        accept: &mut impl FnMut([u8; R_COUNT]),
    ) {
        let next = assigned.len();
        if next == part.len {
            let smaller = stabilizer.iter().any(|map| {
                autos.iter().any(|permutation| {
                    permutation
                        .iter()
                        .map(|&v| map[assigned[v] as usize])
                        .cmp(assigned.iter().copied())
                        .is_lt()
                })
            });
            if !smaller {
                accept(std::array::from_fn(|i| {
                    if i == 0 {
                        ISOLATE
                    } else {
                        assigned[i - 1]
                    }
                }));
            }
            return;
        }
        let forbidden =
            members(graph[next] & (bit(next) - 1)).fold(0, |mask, v| mask | assigned[v]);
        let need = 4 - graph[next].count_ones();
        for color in 1..=FULL_U {
            if color.count_ones() != need || color & forbidden != 0 {
                continue;
            }
            let smaller_swap = (0..U_COUNT).any(|a| {
                color & (1 << a) == 0
                    && (a + 1..U_COUNT).any(|b| {
                        (a < 4) == (b < 4)
                            && color & (1 << b) != 0
                            && assigned.iter().all(|s| ((s >> a) ^ (s >> b)) & 1 == 0)
                    })
            });
            if smaller_swap {
                continue;
            }
            assigned.push(color);
            extend(graph, autos, stabilizer, part, assigned, accept);
            assigned.pop();
        }
    }

    extend(&graph, &autos, &stabilizer, part, &mut Vec::new(), accept);
}

fn normalized_outside_word(word: &[u8]) -> [u8; R_COUNT] {
    // The first row is the most significant bit of a column's signature.
    // Descending signatures put its ones in the least available coordinates.
    let mut signatures = std::array::from_fn::<_, U_COUNT, _>(|column| {
        word.iter().fold(0u8, |value, row| {
            (value << 1) | ((row >> column) & 1)
        })
    });
    signatures.sort_unstable_by(|a, b| b.cmp(a));
    std::array::from_fn(|row| {
        signatures.iter().enumerate().fold(0u8, |mask, (column, value)| {
            mask | (((value >> (word.len() - 1 - row)) & 1) << column)
        })
    })
}

fn connected_profiles(part: Part, accept: &mut impl FnMut([u8; R_COUNT])) {
    assert_eq!(part.len, R_COUNT);
    fn extend(
        graph: &Graph,
        autos: &[Vec<usize>],
        assigned: &mut Vec<u8>,
        accept: &mut impl FnMut([u8; R_COUNT]),
    ) {
        let next = assigned.len();
        if next == R_COUNT {
            let is_minimum = autos.iter().all(|order| {
                let image = std::array::from_fn::<_, R_COUNT, _>(|row| assigned[order[row]]);
                normalized_outside_word(&image).as_slice() >= assigned.as_slice()
            });
            if is_minimum {
                accept(assigned.as_slice().try_into().unwrap());
            }
            return;
        }
        let forbidden =
            members(graph[next] & (bit(next) - 1)).fold(0, |mask, v| mask | assigned[v]);
        let needed = 4 - graph[next].count_ones();
        // Within each equal-prefix class, later rows may break ties.
        let tied: [u8; U_COUNT] = std::array::from_fn(|column| {
            (0..column)
                .filter(|&earlier| assigned.iter().all(|s| ((s >> earlier) ^ (s >> column)) & 1 == 0))
                .fold(0, |mask, earlier| mask | (1 << earlier))
        });
        for row in 1..=FULL_U {
            if row.count_ones() != needed || row & forbidden != 0 {
                continue;
            }
            if tied.iter().enumerate().any(|(column, &earlier)| {
                row & (1 << column) != 0 && earlier & !row != 0
            }) {
                continue;
            }
            assigned.push(row);
            extend(graph, autos, assigned, accept);
            assigned.pop();
        }
    }

    let graph = component_graph(part);
    let autos = automorphisms(&graph, part.len);
    extend(&graph, &autos, &mut Vec::new(), accept);
}

fn visit_profiles(
    parts: &[Part],
    maps: &[[u8; SUPPORT_COUNT]],
    products: &[[u16; MAP_COUNT]],
    local_isolates: bool,
    accept: &mut impl FnMut([u8; R_COUNT]),
) {
    if parts.len() == 1 {
        connected_profiles(parts[0], accept);
        return;
    }
    if !local_isolates && parts.len() == 2 && parts[0].len == 1 {
        connected_one_isolate_profiles(parts[1], maps, accept);
        return;
    }
    let later: BTreeSet<_> = parts.iter().skip(1).copied().collect();
    let options_by_part: BTreeMap<_, _> = parts
        .iter()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|part| (part, options(part, maps, !later.contains(&part))))
        .collect();
    let choices: Vec<_> = parts.iter().map(|part| &options_by_part[part]).collect();
    colorings(
        parts,
        &choices,
        0,
        0,
        &mut Vec::new(),
        products,
        &(0..products.len()).collect::<Vec<_>>(),
        local_isolates,
        &mut |colors| {
            accept(
                colors
                    .iter()
                    .flat_map(|candidate| candidate.word.iter().copied())
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap(),
            );
        },
    );
}

fn run(
    parts: &[Part],
    census_only: bool,
    volume_only: bool,
    dump: bool,
    minimum: usize,
    ceiling: usize,
    local_isolates: bool,
    maps: &[[u8; SUPPORT_COUNT]],
    products: &[[u16; MAP_COUNT]],
) -> Count {
    let rr = rr_graph(parts);
    let autos = automorphisms(&rr, R_COUNT);
    let mut count = Count::default();
    visit_profiles(parts, maps, products, local_isolates, &mut |support| {
        let eligible = max_outside_pairs(&support);
        if !(minimum..=ceiling).contains(&eligible) {
            return;
        }
        count.shapes += 1;
        count.outside_pairs[eligible] += 1;
        if census_only {
            return;
        }
        let type_variants = variants(&support, &rr, &mut count, &autos, maps);
        let cut = incidence(&support);
        let outside = ALL & !((1 << R_COUNT) - 1);
        for variant in type_variants.iter() {
            count.labeled += variant.labels.len() as u64;
            if volume_only {
                continue;
            }
            let bare = std::array::from_fn(|i| {
                cut[i]
                    | rr[i]
                    | if i >= R_COUNT {
                        variant.bare[i] & outside
                    } else {
                        0
                    }
            });
            let ordinary = std::array::from_fn(|i| {
                cut[i]
                    | rr[i]
                    | if i >= R_COUNT {
                        variant.ordinary[i] & outside
                    } else {
                        0
                    }
            });
            for types in variant.labels.iter() {
                if (0..R_COUNT).all(|mark| r_pass(&bare, &ordinary, types, mark)) {
                    count.r_only += 1;
                    let mut assigned = *types;
                    if !choose_grade_nine_purity(&bare, &ordinary, &mut assigned, R_COUNT) {
                        continue;
                    }
                    count.survivors += 1;
                    if dump || count.survivors <= 5 {
                        println!(
                            "survivor {support:?} {bare:?} {ordinary:?} {:?}",
                            types[R_COUNT..]
                                .iter()
                                .map(|k| (k.b, k.c, k.degree))
                                .collect::<Vec<_>>()
                        );
                    }
                }
            }
        }
    });
    count
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let singletons = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--singletons="))
        .expect("specify --singletons=0..7")
        .parse::<usize>()
        .unwrap();
    assert!(singletons <= R_COUNT);
    let isolate_count = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--isolates="))
        .map(|arg| arg.parse::<usize>().unwrap());
    let count_degree_two = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--degree-two="))
        .map(|arg| arg.parse::<usize>().unwrap());
    let only = args.iter().find_map(|arg| arg.strip_prefix("--partition="));
    let ceiling = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--max-outside-pairs="))
        .map(|arg| arg.parse::<usize>().unwrap())
        .unwrap_or(OUTSIDE_PAIRS);
    let minimum = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--min-outside-pairs="))
        .map(|arg| arg.parse::<usize>().unwrap())
        .unwrap_or(0);
    assert!(minimum <= ceiling && ceiling <= OUTSIDE_PAIRS);
    let local_isolates = args.iter().any(|arg| arg == "--local-isolate-cut");
    let edges = args
        .iter()
        .find_map(|arg| arg.strip_prefix("--edges="))
        .map(|arg| arg.parse::<usize>().unwrap());
    if local_isolates {
        assert!(
            edges.is_some_and(|m| m <= 1)
                || (edges.is_some_and(|m| m <= 3)
                    && singletons == 0
                    && count_degree_two == Some(0))
        );
    }
    let skeleton_only = args.iter().any(|arg| arg == "--skeleton-only");
    let census_only = args.iter().any(|arg| arg == "--census-only");
    let volume_only = args.iter().any(|arg| arg == "--volume-only");
    let dump = args.iter().any(|arg| arg == "--dump");
    let maps = if skeleton_only {
        Vec::new()
    } else {
        outside_maps()
    };
    let products = compositions(&maps);
    let mut total = Count::default();
    let mut used = 0;
    let mut classes = BTreeMap::<(usize, usize), usize>::new();
    for parts in uncolored(singletons) {
        let label = name(&parts);
        let isolates = parts.iter().filter(|part| part.len == 1).count();
        let graph = rr_graph(&parts);
        let degree_two = graph[..R_COUNT]
            .iter()
            .filter(|&&edge| size(edge) == 2)
            .count();
        let edge_count = graph.iter().map(|&row| size(row) as usize).sum::<usize>() / 2;
        if edges.is_some_and(|n| n != edge_count)
            || only.is_some_and(|s| s != label)
            || isolate_count.is_some_and(|i| i != isolates)
            || count_degree_two.is_some_and(|i| i != degree_two)
        {
            continue;
        }
        used += 1;
        *classes.entry((isolates, degree_two)).or_default() += 1;
        if skeleton_only {
            println!("{label} isolates {isolates}, degree two {degree_two}");
            continue;
        }
        let count = run(
            &parts,
            census_only,
            volume_only,
            dump,
            minimum,
            ceiling,
            local_isolates,
            &maps,
            &products,
        );
        println!("{label}, isolates {isolates}, degree two {degree_two}: {count:?}");
        total.shapes += count.shapes;
        total.ordinary_states += count.ordinary_states;
        total.ordinary_rejects += count.ordinary_rejects;
        total.high_states += count.high_states;
        total.optimistic_rejects += count.optimistic_rejects;
        total.labeled += count.labeled;
        total.r_only += count.r_only;
        total.survivors += count.survivors;
        for (a, b) in total.outside_pairs.iter_mut().zip(count.outside_pairs) {
            *a += b;
        }
    }
    if only.is_some() {
        assert_eq!(used, 1);
    }
    println!("(isolates, degree two) partition counts: {classes:?}");
    println!("total singletons {singletons}, uncolored {used}: {total:?}");
}
