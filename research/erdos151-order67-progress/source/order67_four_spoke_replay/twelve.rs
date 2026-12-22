use std::io::{self, Read};

const FULL: u16 = (1 << 14) - 1;
const FLOOR: [i16; 5] = [52, 63, 74, 84, 95];
const PROBE_ORDER: [usize; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];

#[derive(Clone, Copy)]
struct Root {
    chosen: u16,
    retained: i16,
    triple: u16,
}

fn indices(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 { return None; }
        let vertex = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(vertex)
    })
}

#[derive(Clone, Copy)]
struct Row {
    chosen: u16,
    t: i16,
    raw_high: i16,
    excess: i16,
    shortage: i16,
    crossings: [u8; 14],
}

impl Row {
    fn new(chosen: u16, adj: &[u16; 14], h: &[i16; 14]) -> Self {
        let crossings = adj.map(|edges| (edges & chosen).count_ones() as u8);
        let excess = indices(FULL ^ chosen).map(|v| (crossings[v] as i16 - 2).max(0)).sum();
        let shortage = indices(FULL ^ chosen).map(|v| (2 - crossings[v] as i16).max(0)).sum();
        Self {chosen, t: chosen.count_ones() as i16, raw_high: indices(chosen).map(|v| h[v]).sum(), excess, shortage, crossings}
    }
}

fn independent(available: u16, chosen: u16, adj: &[u16; 14], h: &[i16; 14], rows: &mut Vec<Row>) {
    if available == 0 {
        rows.push(Row::new(chosen, adj, h));
    } else {
        let v = available.trailing_zeros() as usize;
        let bit = 1 << v;
        let rest = available ^ bit;
        independent(rest, chosen, adj, h, rows);
        independent(rest & !adj[v], chosen | bit, adj, h, rows);
    }
}

fn pure_fixed(fixed: &[i16; 14], h: &[i16; 14]) -> u16 {
    (1..14).filter(|&v| fixed[v] == 8 && h[v] == 1).fold(1u16, |s,v| s | 1 << v)
}

fn low_sum(rows: &[Row], c: &[i16; 14]) -> Vec<i16> {
    rows.iter().map(|row| indices(row.chosen).map(|v| c[v]).sum()).collect()
}

fn probe(v: usize, c: i16, h: i16, rows: &[Row], sums: &[i16], pure: u16, root: Root, first: bool) -> Option<i16> {
    let b = c + h;
    if b < 7 { return Some(0); }
    let mut best = None;
    for (row, &sum) in rows.iter().zip(sums) {
        if row.chosen & (1 << v) != 0 || (v == 0 && row.chosen != root.chosen) { continue; }
        let seen = row.crossings[v] as i16;
        let lost = h - seen;
        let ordinary = 5 * (row.chosen & pure & !1).count_ones() as i16 + 3 * (row.chosen & 1) as i16;
        let first_order = 9.max(b + lost).max(row.t);
        let outside_excess = row.excess - (seen - 2).max(0);
        let outside_shortage = row.shortage - (2 - seen).max(0);
        for n in first_order..=13 {
            if v == 0 && n != 12 { continue; }
            let moves = n - b;
            if row.t > h + 2 * moves - lost { continue; }
            let r = if v == 0 { root.retained } else { (c - moves + lost).max(0) };
            if row.t + r > n { continue; }
            let triple_excess = i16::from(root.triple != 0 && row.chosen & root.triple == root.triple);
            let extra = outside_excess + (seen + r - 2).max(0) + triple_excess;
            if ordinary + extra > 17 * n - 134 { continue; }
            let floor = FLOOR[(n - 9) as usize];
            let slack = sum + row.raw_high + 5 * (n - row.t) - extra - floor;
            let cap = 5 * n + 28 - 7 * row.t - r + sum - floor;
            if slack < 0 || cap < outside_shortage { continue; }
            let f = (r - cap.min(slack + outside_shortage)).max(0);
            best = Some(best.map_or(f, |value: i16| value.min(f)));
            if first || f == 0 { return best; }
        }
    }
    best
}

#[derive(Default, Debug)]
struct Counts {
    graphs: u64,
    optimistic: u64,
    labels: u64,
    typed: u64,
    incidence: u64,
    cover: u64,
}

fn propagate(domains: &mut [u16; 14], h: &[i16; 14], rows: &[Row], pure: u16, root: Root) -> bool {
    loop {
        let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
        let sums = low_sum(rows, &upper);
        let mut changed = false;
        for v in PROBE_ORDER {
            let keep = indices(domains[v]).filter(|&c| probe(v, c as i16, h[v], rows, &sums, pure, root, true).is_some())
                .fold(0u16, |mask, c| mask | (1 << c));
            if keep == 0 { return false; }
            if keep != domains[v] { domains[v] = keep; changed = true; }
        }
        if !changed { return true; }
    }
}

fn assign(domains: [u16; 14], adj: &[u16; 14], h: &[i16; 14], rows: &[Row], root: Root, counts: &mut Counts) {
    if let Some(v) = (0..14).filter(|&v| domains[v].count_ones() > 1).min_by_key(|&v| domains[v].count_ones()) {
        for tag in indices(domains[v]) {
            let mut next = domains;
            next[v] = 1 << tag;
            let pinned = next.map(|mask| if mask.count_ones() == 1 {mask.trailing_zeros() as i16} else {-1});
            if propagate(&mut next, h, rows, pure_fixed(&pinned, h), root) { assign(next, adj, h, rows, root, counts); }
        }
        return;
    }
    counts.labels += 1;
    let c = domains.map(|mask| mask.trailing_zeros() as i16);
    let pure = pure_fixed(&c, h);
    let sums = low_sum(rows, &c);
    let mut f = [0; 14];
    for v in PROBE_ORDER {
        let Some(bound) = probe(v, c[v], h[v], rows, &sums, pure, root, false) else { return; };
        f[v] = bound;
    }
    counts.typed += 1;
    if c.iter().sum::<i16>() + 4 * f.iter().sum::<i16>() <= 265 {
        counts.incidence += 1;
        let demand: i16 = (1..14).map(|v| (f[v] - 2 * ((root.chosen >> v) & 1) as i16).max(0)).sum();
        let capacity = 5 * (12 - root.chosen.count_ones() as i16) - root.retained + 3;
        if demand <= capacity {
            counts.cover += 1;
            println!("{{\"adjacency\":{adj:?},\"c\":{c:?},\"F\":{f:?},\"selected\":{},\"retained\":{},\"triple\":{}}}",
                root.chosen, root.retained, root.triple);
        }
    }
}

fn inspect(adj: [u16; 14], fixed: [i16; 14], root: Root, counts: &mut Counts) {
    counts.graphs += 1;
    let h = adj.map(|a| a.count_ones() as i16);
    let old = adj[0];
    let w = FULL ^ (old | 1);
    let nonempty = indices(w).any(|v| adj[v] & w != 0);
    let needs_old_t = |v: usize, c: i16| c == 7 && h[v] == 3 && old & (1 << v) != 0;
    let mut domains = [0; 14];
    for v in 0..14 {
        if fixed[v] >= 0 {
            if !nonempty && needs_old_t(v, fixed[v]) { return; }
            domains[v] = 1 << fixed[v];
            continue;
        }
        for c in 0..=8 {
            let b = c + h[v];
            let is_old = old & (1 << v) != 0;
            if (6..=11).contains(&b) && b + c <= 17 && (b != 11 || c >= 4)
                && !(is_old && (c == 8 || (b, c) == (11, 6))) && (nonempty || !needs_old_t(v, c)) {
                domains[v] |= 1 << c;
            }
        }
        if domains[v] == 0 { return; }
    }
    let mut rows = Vec::with_capacity(1024);
    independent(FULL, 0, &adj, &h, &mut rows);
    if !propagate(&mut domains, &h, &rows, pure_fixed(&fixed, &h), root) { return; }
    counts.optimistic += 1;
    assign(domains, &adj, &h, &rows, root, counts);
}

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    assert_eq!(input.len() % 46, 0);
    let mut totals = Counts::default();
    for row in input.chunks_exact(46) {
        let adj = std::array::from_fn(|v| u16::from_le_bytes([row[2 * v], row[2 * v + 1]]));
        let fixed = std::array::from_fn(|v| row[28 + v] as i16 - 1);
        let chosen = u16::from_le_bytes([row[42], row[43]]);
        let added = chosen & !adj[0];
        let triple = if row[44] == 3 && added.count_ones() == 2 && indices(added).all(|v| fixed[v] == 8) {
            added | 1
        } else { 0 };
        let root = Root {chosen, retained: row[44] as i16, triple};
        inspect(adj, fixed, root, &mut totals);
        if totals.graphs % 50_000 == 0 { eprintln!("{totals:?}"); }
    }
    println!("{totals:?}");
    Ok(())
}
