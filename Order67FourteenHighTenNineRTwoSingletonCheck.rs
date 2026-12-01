//! Necessary high-graph tests for nine boundary R=(9,5), with exactly two singleton supports.
use std::env;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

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
    let mut seen = 0_u32;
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

fn support_types(templates: &[Vec<Role>], kinds: &[Kind; N]) -> bool {
    let mut sums = [[0_i16; 4]; 32];
    for mask in 1_usize..32 {
        let bit = mask.trailing_zeros() as usize;
        let k = kinds[R_COUNT + bit];
        let [bare, deficit, intrinsic, capacity] = sums[mask & (mask - 1)];
        sums[mask] = [
            bare + k.b,
            deficit + 6 - k.c,
            intrinsic + k.ordinary_cost(),
            capacity + k.degree + if k.pure { 1 } else { 2 },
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

fn variants(support: &[u8; R_COUNT]) -> Vec<Variant> {
    let fixed = incidence(support);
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
            templates: &[Vec<Role>],
            out: &mut Vec<[Kind; N]>,
        ) {
            if at == U_COUNT {
                if support_types(templates, row) {
                    out.push(*row);
                }
                return;
            }
            for &k in &domains[at] {
                row[R_COUNT + at] = k;
                label(at + 1, domains, row, templates, out);
            }
        }
        let templates = support_templates(&ordinary, support);
        let mut labels = Vec::new();
        label(0, &domains, &mut [R_KIND; N], &templates, &mut labels);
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
    DoubleTree(usize, [usize; 2], [usize; 2]),
    CycleTwo([usize; 2], [usize; 2]),
    CycleSplit(usize, usize, [usize; 2]),
    Theta([usize; 3]),
    TwoCycles(usize, usize, usize),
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

fn compositions(maps: &[[u8; 32]]) -> Vec<[usize; 120]> {
    let indices: BTreeMap<[u8; 5], _> = maps
        .iter()
        .enumerate()
        .map(|(i, map)| (std::array::from_fn(|v| map[1 << v]), i))
        .collect();
    maps.iter()
        .map(|outer| {
            std::array::from_fn(|inner| {
                indices[&std::array::from_fn(|v| outer[maps[inner][1 << v] as usize])]
            })
        })
        .collect()
}

fn options(part: Part, maps: &[[u8; 32]], first_only: bool) -> Vec<Colour> {
    let graph = component_graph(part);
    let autos = automorphisms(&graph, part.len);
    fn encode(word: impl Iterator<Item = u8>) -> u64 {
        word.fold(0, |code, mask| (code << 5) | u64::from(mask))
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
            for p in 0..120 {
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

fn canonical_prefix(parts: &[Part], colors: &[&Colour], products: &[[usize; 120]]) -> bool {
    let len = colors.len();
    products.iter().all(|composition| {
        let mut moved = [0; R_COUNT];
        for (i, c) in colors.iter().enumerate() {
            let (images, shift) = c.orbit.as_ref().unwrap();
            moved[i] = images[composition[*shift]];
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
            .is_ge()
    })
}

fn colorings<'a>(
    parts: &[Part],
    all_options: &[&'a Vec<Colour>],
    next: usize,
    start: usize,
    assigned: &mut Vec<&'a Colour>,
    products: &[[usize; 120]],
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
        if canonical_prefix(parts, assigned, products) {
            colorings(
                parts,
                all_options,
                next + 1,
                start_next,
                assigned,
                products,
                accept,
            );
        }
        assigned.pop();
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
            Mode::CycleTail(c) => format!("l{c}-{}", p.len - c),
            Mode::DoubleTree(bridge, [a, b], [c, d]) => format!("tt{bridge}-{a}-{b}-{c}-{d}"),
            Mode::CycleTwo([a, b], [c, d]) => format!("ct{a}-{b}-{c}-{d}"),
            Mode::CycleSplit(c, bridge, [a, b]) => format!("cs{c}-{bridge}-{a}-{b}"),
            Mode::Theta([a, b, c]) => format!("th{a}-{b}-{c}"),
            Mode::TwoCycles(a, b, bridge) => format!("cc{a}-{b}-{bridge}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn add_path(graph: &mut Graph, from: usize, to: Option<usize>, length: usize, next: &mut usize) {
    let internal = length - usize::from(to.is_some());
    let mut prev = from;
    for _ in 0..internal {
        join(graph, prev, *next);
        prev = *next;
        *next += 1;
    }
    if let Some(endpoint) = to {
        join(graph, prev, endpoint);
    }
}

fn component_graph(part: Part) -> Graph {
    let mut graph = [0; N];
    let mut next = 2;
    match part.mode {
        Mode::Isolate => {
            next = 1;
        }
        Mode::Path | Mode::Cycle => {
            next = 1;
            if part.mode == Mode::Path {
                add_path(&mut graph, 0, None, part.len - 1, &mut next);
            } else {
                add_path(&mut graph, 0, Some(0), part.len, &mut next);
            }
        }
        Mode::Tree(arms) => {
            next = 1;
            for arm in arms {
                add_path(&mut graph, 0, None, arm, &mut next);
            }
        }
        Mode::CycleTail(cycle) => {
            next = 1;
            add_path(&mut graph, 0, Some(0), cycle, &mut next);
            add_path(&mut graph, 0, None, part.len - cycle, &mut next);
        }
        Mode::DoubleTree(bridge, left, right) => {
            add_path(&mut graph, 0, Some(1), bridge, &mut next);
            for arm in left {
                add_path(&mut graph, 0, None, arm, &mut next);
            }
            for arm in right {
                add_path(&mut graph, 1, None, arm, &mut next);
            }
        }
        Mode::CycleTwo(paths, arms) => {
            for path in paths {
                add_path(&mut graph, 0, Some(1), path, &mut next);
            }
            for (v, arm) in arms.into_iter().enumerate() {
                add_path(&mut graph, v, None, arm, &mut next);
            }
        }
        Mode::CycleSplit(cycle, bridge, arms) => {
            add_path(&mut graph, 0, Some(0), cycle, &mut next);
            add_path(&mut graph, 0, Some(1), bridge, &mut next);
            for arm in arms {
                add_path(&mut graph, 1, None, arm, &mut next);
            }
        }
        Mode::Theta(paths) => {
            for path in paths {
                add_path(&mut graph, 0, Some(1), path, &mut next);
            }
        }
        Mode::TwoCycles(a, b, bridge) => {
            add_path(&mut graph, 0, Some(0), a, &mut next);
            add_path(&mut graph, 1, Some(1), b, &mut next);
            add_path(&mut graph, 0, Some(1), bridge, &mut next);
        }
    }
    assert_eq!(next, part.len);
    assert!((0..part.len).all(|v| independent(&graph, graph[v])));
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

fn two_branch_catalogue() -> Vec<Part> {
    let mut list = Vec::new();
    for bridge in 1..R_COUNT {
        for a in 1..R_COUNT {
            for b in a..R_COUNT {
                for c in 1..R_COUNT {
                    for d in c..R_COUNT {
                        let len = 1 + bridge + a + b + c + d;
                        if len <= R_COUNT && [a, b] <= [c, d] {
                            list.push(Part {
                                mode: Mode::DoubleTree(bridge, [a, b], [c, d]),
                                len,
                            });
                        }
                    }
                }
            }
        }
    }
    for a in 1..R_COUNT {
        for b in a..R_COUNT {
            if a + b < 4 {
                continue;
            }
            for c in 1..R_COUNT {
                for d in c..R_COUNT {
                    let len = a + b + c + d;
                    if len <= R_COUNT {
                        list.push(Part {
                            mode: Mode::CycleTwo([a, b], [c, d]),
                            len,
                        });
                    }
                }
            }
        }
    }
    for cycle in 4..R_COUNT {
        for bridge in 1..R_COUNT {
            for a in 1..R_COUNT {
                for b in a..R_COUNT {
                    let len = cycle + bridge + a + b;
                    if len <= R_COUNT {
                        list.push(Part {
                            mode: Mode::CycleSplit(cycle, bridge, [a, b]),
                            len,
                        });
                    }
                }
            }
        }
    }
    for a in 1..=R_COUNT {
        for b in a..=R_COUNT {
            if a + b < 4 {
                continue;
            }
            for c in b..=R_COUNT {
                let len = a + b + c - 1;
                if len <= R_COUNT {
                    list.push(Part {
                        mode: Mode::Theta([a, b, c]),
                        len,
                    });
                }
            }
        }
    }
    for a in 4..=R_COUNT {
        for b in a..=R_COUNT {
            for bridge in 1..R_COUNT {
                let len = a + b + bridge - 1;
                if len <= R_COUNT {
                    list.push(Part {
                        mode: Mode::TwoCycles(a, b, bridge),
                        len,
                    });
                }
            }
        }
    }
    list
}

fn all_components() -> Vec<Vec<Part>> {
    let ordinary = part_catalogue();
    let single = branch_catalogue();
    let mut lists = Vec::new();
    let mut complete = |branching: &[Part]| {
        let covered = branching.iter().map(|p| p.len).sum::<usize>();
        if covered > R_COUNT {
            return;
        }
        let mut rests = Vec::new();
        partitions(R_COUNT - covered, 0, &ordinary, &mut Vec::new(), &mut rests);
        for mut rest in rests {
            rest.extend(branching);
            lists.push(rest);
        }
    };
    for (i, &left) in single.iter().enumerate() {
        for &right in &single[i..] {
            complete(&[left, right]);
        }
    }
    for part in two_branch_catalogue() {
        complete(&[part]);
    }
    lists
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
    let products = compositions(&maps);
    let lists = all_components();
    assert_eq!(lists.len(), 88);
    let appears_later: BTreeSet<_> = lists
        .iter()
        .flat_map(|parts| parts.iter().skip(1).copied())
        .collect();
    println!("{} component partitions", lists.len());
    let mut total = Count::default();
    let mut option_cache = BTreeMap::new();
    for parts in lists {
        let label = name(&parts);
        if only.is_some_and(|s| s != label) {
            continue;
        }
        for &part in &parts {
            option_cache
                .entry(part)
                .or_insert_with(|| options(part, &maps, !appears_later.contains(&part)));
        }
        let choices: Vec<_> = parts.iter().map(|part| &option_cache[part]).collect();
        let rr = rr_graph(&parts);
        assert_eq!(
            rr[..R_COUNT]
                .iter()
                .filter(|&&edges| size(edges) == 3)
                .count(),
            2
        );
        let mut count = Count::default();
        let mut type_cache = BTreeMap::new();
        colorings(
            &parts,
            &choices,
            0,
            0,
            &mut Vec::new(),
            &products,
            &mut |colors| {
                let support: [u8; R_COUNT] = colors
                    .iter()
                    .flat_map(|v| v.word.iter().copied())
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
                // Type candidates are invariant under relabeling the R
                // vertices, since the prefilter uses only R--U incidences.
                let mut sorted_support = support;
                sorted_support.sort_unstable();
                let type_variants = type_cache
                    .entry(sorted_support)
                    .or_insert_with(|| variants(&sorted_support));
                let cut = incidence(&support);
                let u = ALL & !((1 << R_COUNT) - 1);
                for variant in type_variants.iter() {
                    count.labeled += variant.labels.len() as u64;
                    if volume_only {
                        continue;
                    }
                    let bare = std::array::from_fn(|i| {
                        cut[i] | rr[i] | if i >= R_COUNT { variant.bare[i] & u } else { 0 }
                    });
                    let ordinary = std::array::from_fn(|i| {
                        cut[i]
                            | rr[i]
                            | if i >= R_COUNT {
                                variant.ordinary[i] & u
                            } else {
                                0
                            }
                    });
                    for types in &variant.labels {
                        if !(0..R_COUNT).all(|p| r_pass(&bare, &ordinary, types, p)) {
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
            },
        );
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
        assert_eq!(total.shapes, 38_235);
        if !census_only {
            assert_eq!(total.labeled, 3_883_906);
        }
        if !census_only && !volume_only {
            assert_eq!(total.survivors, 0);
        }
    }
}
