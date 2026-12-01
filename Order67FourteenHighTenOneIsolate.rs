// Exhaust the high bare cut for a sole isolated (7,7) high.
// Compile with rustc -O, then run with mode no-t or t and an optional row number.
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
fn bounds(kind: Kind, with_t: bool) -> Bound {
    let (b, c) = kind;
    let pure = b == 9 && c >= 5;
    let ordinary_cost = if pure {
        5
    } else if b == 9 {
        2
    } else if (b, c) == (8, 6) || (!with_t && (b, c) == (8, 5)) {
        3
    } else if (b, c) == (7, 7) {
        4
    } else if (b, c) == (7, 6) {
        1
    } else {
        0
    };
    let low = if pure {
        c - 1
    } else if (b, c) == (8, 6) || (!with_t && (b, c) == (9, 4)) {
        c
    } else if b == 9 || (b == 8 && (c == 4 || c == 5)) || (b == 7 && c >= 5) {
        c + 2
    } else {
        13 - (b - c)
    };
    [b, 7 - c, ordinary_cost, low]
}
fn high_types(h: i16, with_t: bool) -> Vec<Kind> {
    (6..=9)
        .filter_map(|b| {
            let c = b - h;
            if !(0..=6).contains(&c) || (!with_t && (b, c) == (9, 6)) {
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

fn known_good(kind: Kind) -> bool {
    let (b, c) = kind;
    (b == 9 && c >= 5) || (b, c) == (8, 6)
}
fn degree_upper(kind: Kind) -> i16 {
    match kind {
        (9, 5) | (9, 6) => 9,
        (9, _) => 11,
        (8, 6) => 10,
        (7, 7) => 9,
        (7, 6) => 12,
        _ => 13,
    }
}
fn t_private_capacity(
    adj: &Graph,
    k: &[Kind; N],
    d_max: &[i16; N],
    pure: &[bool; N],
    values: &[Bound; N],
    mark: usize,
) -> bool {
    let old = adj[mark];
    let mut gain = 33;
    each(old, |i| {
        gain -= d_max[i] + if pure[i] { 1 } else { 2 };
    });
    if gain <= 0 {
        return true;
    }
    let mut held = FULL ^ (old | bit(mark));
    each(old, |i| held &= !adj[i]);
    let pool: Vec<_> = (0..N).filter(|i| held & bit(*i) != 0).collect();
    let full = (1 << pool.len()) - 1;
    let bad: Vec<_> = pool
        .iter()
        .map(|&i| !known_good(k[i]) && !pure[i])
        .collect();
    if 3 * bad.iter().filter(|&&x| x).count() / 5 < gain as usize {
        return false;
    }
    let pair_ok = |i: usize, j: usize| {
        adj[pool[i]] & bit(pool[j]) == 0
            && probe_pass(
                &probe_for(mark, old, 10, old | bit(pool[i]) | bit(pool[j]), 5),
                adj,
                adj,
                values,
            )
    };
    let mut groups = Vec::new();
    for mask in 1..=full {
        let size = n(mask);
        if !(2..=5).contains(&size) {
            continue;
        }
        let mut vertices = Vec::new();
        each(mask, |i| vertices.push(i));
        if size == 2 {
            let (i, j) = (vertices[0], vertices[1]);
            if bad[i] && bad[j] && pair_ok(i, j) {
                groups.push((mask, 1));
            }
            continue;
        }
        let mut pairs = Vec::new();
        let mut possible = true;
        for a in 0..vertices.len() {
            for b in a + 1..vertices.len() {
                let (i, j) = (vertices[a], vertices[b]);
                let (miss, see) = (pair_ok(i, j), bad[i] && bad[j]);
                if adj[pool[i]] & bit(pool[j]) != 0 || (!miss && !see) {
                    possible = false;
                }
                pairs.push((a, b, miss, see));
            }
        }
        if !possible {
            continue;
        }
        let is_nine: Vec<_> = vertices.iter().map(|&i| k[pool[i]].0 == 9).collect();
        fn holder(
            pairs: &[(usize, usize, bool, bool)],
            step: usize,
            g: &mut [u16],
            is_nine: &[bool],
        ) -> bool {
            if step == pairs.len() {
                for a in 0..g.len() {
                    for b in a + 1..g.len() {
                        for c in b + 1..g.len() {
                            if g[a] & (bit(b) | bit(c)) == 0 && g[b] & bit(c) == 0 {
                                return false;
                            }
                        }
                    }
                }
                return true;
            }
            let (a, b, miss, see) = pairs[step];
            if miss && holder(pairs, step + 1, g, is_nine) {
                return true;
            }
            if !see || g[a] & g[b] != 0 || (is_nine[a] && g[a] != 0) || (is_nine[b] && g[b] != 0) {
                return false;
            }
            g[a] |= bit(b);
            g[b] |= bit(a);
            let ok = holder(pairs, step + 1, g, is_nine);
            g[a] ^= bit(b);
            g[b] ^= bit(a);
            ok
        }
        if holder(&pairs, 0, &mut vec![0; vertices.len()], &is_nine) {
            groups.push((mask, size - 2));
        }
    }
    let mut dp = vec![0_i16; full as usize + 1];
    for mask in 1..=full {
        for &(set, profit) in &groups {
            if set & mask == set {
                dp[mask as usize] = dp[mask as usize].max(profit + dp[(mask ^ set) as usize]);
            }
        }
        if dp[mask as usize] >= gain {
            return true;
        }
    }
    false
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

fn can_have_nonbare_nine(
    adj: &Graph,
    values: &[Bound; N],
    pure: &[bool; N],
    allow_w: Option<u16>,
    mark: usize,
    c: i16,
) -> bool {
    let old = adj[mark];
    if probe_pass(&probe_for(mark, old, 10, old, c), adj, adj, values) {
        return true;
    }
    let pool = FULL ^ (old | bit(mark));
    let mut possible = 0;
    each(pool, |i| {
        if pure[i] || (i == N - 1 && allow_w.is_some_and(|a| a & bit(mark) == 0)) {
            return;
        }
        if probe_pass(&probe_for(mark, old, 10, old | bit(i), c), adj, adj, values) {
            possible |= bit(i);
        }
    });
    let mut can_have_pair = false;
    each(possible, |i| {
        if possible & !adj[i] & !bit(i) != 0 {
            can_have_pair = true;
        }
    });
    can_have_pair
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

fn required_extra(
    adj: &Graph,
    values: &[Bound; N],
    kinds: &[Kind; N],
    mark: usize,
    extra: Option<usize>,
) -> bool {
    let (b, c) = kinds[mark];
    if b == 9 {
        let old = adj[mark];
        let support = old | extra.map_or(0, bit);
        let mut p = probe_for(mark, old, 10, support, c);
        p.hi_cost -= 1;
        if extra.is_none() {
            p.lo_low += 1;
        }
        return probe_pass(&p, adj, adj, values);
    }
    if b == 8 {
        return can_append_eight_extra(adj, values, mark, c, extra);
    }
    true
}

fn w_extra_support(
    adj: &Graph,
    values: &[Bound; N],
    initial: u16,
    pool: u16,
    min_n: i16,
    max_n: i16,
    high_cap_9: i16,
    high_cap_10: i16,
) -> bool {
    fn candidate(
        adj: &Graph,
        values: &[Bound; N],
        s: u16,
        mut pool: u16,
        n0: i16,
        lo: i16,
        hi: i16,
        extra_is_low: bool,
    ) -> bool {
        if n(s) <= hi && n(s) >= lo {
            let mut p = probe_for(N - 1, 0, n0, s, if n0 == 9 { 6 } else { 5 });
            // The original appended neighbor remains in an admissible support.
            p.hi_cost -= 1;
            if extra_is_low {
                p.lo_low += 1;
            }
            if probe_pass(&p, adj, adj, values) {
                return true;
            }
        }
        if n(s) >= hi {
            return false;
        }
        while pool != 0 {
            let i = idx(pool);
            pool &= pool - 1;
            if candidate(
                adj,
                values,
                s | bit(i),
                pool & !adj[i],
                n0,
                lo,
                hi,
                extra_is_low,
            ) {
                return true;
            }
        }
        false
    }
    (min_n..=max_n).any(|n0| {
        candidate(
            adj,
            values,
            initial,
            pool,
            n0,
            if initial == 0 { 4 } else { 1 },
            if n0 == 9 { high_cap_9 } else { high_cap_10 },
            initial == 0,
        )
    })
}
fn check_ordinary(
    adj: &Graph,
    kinds: &[Kind; N],
    input_values: &[Bound; N],
    domains: &[Vec<Label>],
    chosen: &[usize; N],
    with_t: bool,
    allowed_w: Option<u16>,
) -> bool {
    let mut values = *input_values;
    let mut d_max = std::array::from_fn(|i| {
        let kind = kinds[i];
        if !with_t && kind == (8, 5) {
            10
        } else {
            degree_upper(kind)
        }
    });
    let mut pure = std::array::from_fn(|i| matches!(kinds[i], (9, 5) | (9, 6)));
    loop {
        let mut update = false;
        for i in 0..N {
            let (b, c) = kinds[i];
            let mut proposed = d_max[i];
            let mut becomes_pure = false;
            if b == 9 && !pure[i] && !can_have_nonbare_nine(adj, &values, &pure, allowed_w, i, c) {
                proposed = 9;
                becomes_pure = true;
            } else if b == 8 && !pure[i] {
                if !can_have_nonbare_eight(adj, &values, &pure, allowed_w, i, c) {
                    proposed = 8;
                    becomes_pure = true;
                } else if proposed > 10
                    && !can_append_extras(adj, &values, &pure, allowed_w, i, (b, c))
                {
                    proposed = 10;
                }
            } else if b == 7
                && proposed > 12
                && !can_append_extras(adj, &values, &pure, allowed_w, i, (b, c))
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
        if let Some(neighbors) = allowed_w {
            if (0..N).any(|i| neighbors & bit(i) != 0 && pure[i]) {
                return false;
            }
            values[N - 1][3] = values[N - 1][3].min(9 - n(neighbors));
        }
        if !update {
            break;
        }
    }
    let mut low_pool = 0;
    for i in 0..N - 1 {
        if kinds[i].0 == 9 {
            low_pool |= bit(i);
        }
    }
    let low_extra = w_extra_support(adj, &values, 0, low_pool, 10, 10, 3, 4);
    if !low_extra {
        values[N - 1][3] = values[N - 1][3].min(7);
        if let Some(neighbors) = allowed_w {
            if n(neighbors) == 1 {
                return false;
            }
            if neighbors == 0 {
                pure[N - 1] = true;
                d_max[N - 1] = 7;
                values[N - 1][2] = 7;
                values[N - 1][3] = 6;
            }
        }
    }
    if let Some(neighbors) = allowed_w {
        if n(neighbors) == 1 {
            let i = idx(neighbors);
            if known_good(kinds[i])
                || (!with_t && kinds[i] == (9, 4))
                || !required_extra(adj, &values, kinds, i, None)
            {
                return false;
            }
        }
        if n(neighbors) == 2 {
            let i = idx(neighbors);
            let j = idx(neighbors ^ bit(i));
            if adj[i] & bit(j) != 0
                || adj[i] & adj[j] != 0
                || !required_extra(adj, &values, kinds, i, Some(j))
                || !required_extra(adj, &values, kinds, j, Some(i))
            {
                return false;
            }
        }
        let mut good = true;
        each(neighbors, |i| {
            let pool = (FULL ^ bit(N - 1) ^ bit(i)) & !adj[i];
            if !w_extra_support(adj, &values, bit(i), pool, 9, 10, 3, 5)
                || !required_extra(adj, &values, kinds, i, Some(N - 1))
            {
                good = false;
            }
        });
        if !good {
            return false;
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
    if with_t
        && (0..N).any(|i| {
            kinds[i] == (9, 6) && !t_private_capacity(adj, kinds, &d_max, &pure, &values, i)
        })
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
fn typed(
    adj: &Graph,
    known: &[Option<Kind>; N],
    with_t: bool,
    mut witness: impl FnMut(&[Kind; N]),
) -> u64 {
    let kinds: Vec<_> = (0..N)
        .map(|i| {
            if let Some(k) = known[i] {
                vec![k]
            } else {
                high_types(n(adj[i]), with_t)
            }
        })
        .collect();
    let mut values = [[0; 4]; N];
    for i in 0..N {
        match upper(kinds[i].iter().map(|&k| bounds(k, with_t))) {
            Some(b) => values[i] = b,
            None => return 0,
        }
    }
    let mut domains: Vec<Vec<Label>> = (0..N)
        .map(|i| {
            kinds[i]
                .iter()
                .map(|&kind| Label {
                    kind,
                    bound: bounds(kind, with_t),
                    probes: probe_supports(adj, i, kind)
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
        with_t: bool,
        witness: &mut impl FnMut(&[Kind; N]),
    ) -> u64 {
        if step == N {
            let kinds = std::array::from_fn(|i| domains[i][chosen[i]].kind);
            if !check_ordinary(adj, &kinds, values, domains, chosen, with_t, None) {
                return 0;
            }
            let w_candidates: Vec<_> = (0..N - 1)
                .filter(|&i| !matches!(kinds[i], (9, 5) | (9, 6)))
                .collect();
            let ordinary_w = std::iter::once(0)
                .chain(w_candidates.iter().map(|&i| bit(i)))
                .chain(w_candidates.iter().enumerate().flat_map(|(a, &i)| {
                    w_candidates[a + 1..].iter().map(move |&j| bit(i) | bit(j))
                }));
            if !ordinary_w.into_iter().any(|neighbors| {
                check_ordinary(
                    adj,
                    &kinds,
                    values,
                    domains,
                    chosen,
                    with_t,
                    Some(neighbors),
                )
            }) {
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
                count += visit(
                    step + 1,
                    order,
                    domains,
                    values,
                    chosen,
                    adj,
                    with_t,
                    witness,
                );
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
        with_t,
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
    known: [Option<Kind>; N],
    forced: Graph,
    possible: Graph,
    edges: Vec<(usize, usize)>,
    pairs: Vec<(usize, usize)>,
    probes: Vec<Vec<Probe>>,
    core_mask_maps: Vec<Vec<u16>>,
    intervals: Vec<Vec<Vec<Option<Bound>>>>,
    c: Counts,
    with_t: bool,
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
            let count = typed(&self.forced, &self.known, self.with_t, |kind| {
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
        let start = core + usize::from(self.with_t);
        if self.with_t {
            self.forced[core] = at_mark;
            each(at_mark, |i| self.forced[i] |= bit(core));
        }
        for (j, &col) in cols.iter().enumerate() {
            let x = start + j;
            self.forced[x] = col;
            each(col, |i| self.forced[i] |= bit(x));
        }
        self.possible = self.forced;
        self.edges.clear();
        self.pairs.clear();
        for i in start..N - 1 {
            if i + 1 < N - 1 && cols[i - start] == cols[i + 1 - start] {
                self.pairs.push((i, i + 1));
            }
            for j in i + 1..N - 1 {
                if self.forced[i] & self.forced[j] == 0 {
                    self.edges.push((i, j));
                    self.possible[i] |= bit(j);
                    self.possible[j] |= bit(i);
                }
            }
        }
        self.probes = (0..start)
            .map(|i| probe_supports(&self.forced, i, self.known[i].unwrap()))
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

fn core_mask_maps(core: &[Kind], at_mark: u16) -> Vec<Vec<u16>> {
    fn visit(
        core: &[Kind],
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
fn rows(with_t: bool) -> Vec<Vec<Kind>> {
    fn partitions(
        count: usize,
        budget: i16,
        first: i16,
        prefix: &mut Vec<Kind>,
        rows: &mut Vec<Vec<Kind>>,
        last: Option<Kind>,
    ) {
        if count == 0 {
            let mut row = prefix.clone();
            if let Some(last) = last {
                row.push(last);
            }
            rows.push(row);
            return;
        }
        for d in first..=7.min(budget) {
            prefix.push((9, 7 - d));
            partitions(count - 1, budget - d, d, prefix, rows, last);
            prefix.pop();
        }
    }
    let mut result = Vec::new();
    let (count, budget, min) = if with_t { (5, 8, 1) } else { (4, 11, 2) };
    partitions(count, budget, min, &mut Vec::new(), &mut result, None);
    for d in 1..=budget - min * (count as i16 - 1) {
        partitions(
            count - 1,
            budget - d,
            min,
            &mut Vec::new(),
            &mut result,
            Some((8, 7 - d)),
        );
    }
    result
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let with_t = match args.get(1).map(String::as_str) {
        Some("t") => true,
        Some("no-t") => false,
        _ => panic!("Specify t or no-t"),
    };
    let only = args.get(2).map(|x| x.parse::<usize>().unwrap());
    let profiles = rows(with_t);
    if let Some(index) = only {
        assert!(index < profiles.len(), "profile index is out of range");
    }
    let profile_count = profiles.len();
    let mut totals = Counts::default();
    for (index, core) in profiles.into_iter().enumerate() {
        if only.is_some_and(|j| j != index) {
            continue;
        }
        let mut known = [None; N];
        for (i, &k) in core.iter().enumerate() {
            known[i] = Some(k);
        }
        if with_t {
            known[core.len()] = Some((9, 6));
        }
        known[N - 1] = Some((7, 7));
        let intervals = (0..N)
            .map(|i| {
                (0..N)
                    .map(|lo| {
                        (0..N)
                            .map(|hi| {
                                if lo > hi {
                                    return None;
                                }
                                if let Some(k) = known[i] {
                                    return Some(bounds(k, with_t));
                                }
                                upper(
                                    (lo..=hi)
                                        .flat_map(|h| high_types(h as i16, with_t))
                                        .map(|k| bounds(k, with_t)),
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
            core_mask_maps: vec![],
            intervals,
            c: Counts::default(),
            with_t,
            examples: 0,
        };
        let delta: i16 = core.iter().map(|&(_, c)| 7 - c).sum();
        let sum: i16 = core.iter().map(|&(b, _)| b).sum();
        let start = core.len() + usize::from(with_t);
        let mut marks: Vec<u16> = vec![];
        for m in 0..1 << core.len() {
            if (with_t && n(m) != 3) || (!with_t && m != 0) {
                continue;
            }
            let representative = |x: u16| {
                let mut a: Vec<_> = core
                    .iter()
                    .enumerate()
                    .map(|(i, &k)| (k, x & bit(i) != 0))
                    .collect();
                a.sort_unstable();
                a
            };
            if marks
                .iter()
                .any(|&before| representative(before) == representative(m))
            {
                continue;
            }
            marks.push(m);
            search.core_mask_maps = core_mask_maps(&core, m);
            let mut row: Vec<i16> = core
                .iter()
                .enumerate()
                .map(|(i, &(b, c))| b - c - i16::from(m & bit(i) != 0))
                .collect();
            search.paint(
                &mut Vec::new(),
                &mut row,
                0,
                (N - 1 - start) as i16,
                sum - if with_t { 44 } else { 35 },
                if with_t { 8 - delta } else { 11 - delta },
                m,
                core.len(),
            );
        }
        println!("{index} {core:?} {:?}", search.c);
        assert_eq!(search.c.shapes, 0, "unexcluded high graph in profile {index}");
        assert_eq!(search.c.labels, 0, "unexcluded type assignment in profile {index}");
        totals.cuts += search.c.cuts;
        totals.completions += search.c.completions;
        totals.pretyped += search.c.pretyped;
        totals.pruned += search.c.pruned;
    }
    if only.is_none() {
        let expected = if with_t {
            (21, 3_580, 963_598, 69_207, 510_190)
        } else {
            (32, 598, 1_057_666, 170_882, 547_002)
        };
        assert_eq!(
            (profile_count, totals.cuts, totals.completions, totals.pretyped, totals.pruned),
            expected,
            "unexpected full replay counts"
        );
        println!("Total {profile_count} profiles {totals:?}");
    }
}
