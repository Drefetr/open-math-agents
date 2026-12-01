use std::io::{self, Read};

const FULL: u16 = (1 << 14) - 1;
const FIXED_SUPPORT: u16 = 1 | (15 << 8);
const FLOOR: [i16; 5] = [52, 63, 74, 84, 95];
const PROBE_ORDER: [usize; 13] = [0, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7];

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
    (0..14).filter(|&v| fixed[v] == 8 && h[v] == 1).fold(0u16, |s,v| s | 1 << v)
}

fn low_sum(rows: &[Row], c: &[i16; 14]) -> Vec<i16> {
    rows.iter().map(|row| indices(row.chosen).map(|v| c[v]).sum()).collect()
}

fn probe(v: usize, c: i16, h: i16, rows: &[Row], sums: &[i16], pure: u16, first: bool) -> Option<i16> {
    let b = c + h;
    if b < 7 { return Some(0); }
    let mut best = None;
    for (row, &sum) in rows.iter().zip(sums) {
        if row.chosen & (1 << v) != 0 || (v == 1 && row.chosen != FIXED_SUPPORT) { continue; }
        let seen = row.crossings[v] as i16;
        let lost = h - seen;
        let ordinary = 5 * (row.chosen & pure).count_ones() as i16;
        let first_order = 9.max(b + lost).max(row.t);
        let outside_excess = row.excess - (seen - 2).max(0);
        let outside_shortage = row.shortage - (2 - seen).max(0);
        for n in first_order..=13 {
            if v == 1 && n != 11 { continue; }
            let moves = n - b;
            if row.t > h + 2 * moves - lost { continue; }
            let r = (c - moves + lost).max(0);
            if row.t + r > n { continue; }
            let extra = outside_excess + (seen + r - 2).max(0);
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
}

fn propagate(domains: &mut [u16; 14], h: &[i16; 14], rows: &[Row], pure: u16) -> bool {
    loop {
        let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
        let sums = low_sum(rows, &upper);
        let mut changed = false;
        for v in [1, 0, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6, 7] {
            let keep = indices(domains[v]).filter(|&c| probe(v, c as i16, h[v], rows, &sums, pure, true).is_some())
                .fold(0u16, |mask, c| mask | (1 << c));
            if keep == 0 { return false; }
            if keep != domains[v] { domains[v] = keep; changed = true; }
        }
        if !changed { return true; }
    }
}

fn assign(domains: [u16; 14], adj: &[u16; 14], h: &[i16; 14], rows: &[Row], counts: &mut Counts) {
    if let Some(v) = (0..14).filter(|&v| domains[v].count_ones() > 1).min_by_key(|&v| domains[v].count_ones()) {
        for tag in indices(domains[v]) {
            let mut next = domains;
            next[v] = 1 << tag;
            let pinned = next.map(|mask| if mask.count_ones() == 1 {mask.trailing_zeros() as i16} else {-1});
            if propagate(&mut next, h, rows, pure_fixed(&pinned, h)) { assign(next, adj, h, rows, counts); }
        }
        return;
    }
    counts.labels += 1;
    let c = domains.map(|mask| mask.trailing_zeros() as i16);
    let pure = pure_fixed(&c, h);
    let sums = low_sum(rows, &c);
    let mut f = [0; 14];
    for v in [1].into_iter().chain(PROBE_ORDER) {
        let Some(bound) = probe(v, c[v], h[v], rows, &sums, pure, false) else { return; };
        f[v] = bound;
    }
    counts.typed += 1;
    if c.iter().sum::<i16>() + 4 * f.iter().sum::<i16>() <= 265 {
        counts.incidence += 1;
        if counts.incidence <= 32 { println!("PASS {adj:?} {c:?} {f:?}"); }
    }
}

fn inspect(adj: [u16; 14], fixed: [i16; 14], counts: &mut Counts) {
    counts.graphs += 1;
    let h = adj.map(|a| a.count_ones() as i16);
    let mut domains = [0; 14];
    for v in 0..14 {
        if fixed[v] >= 0 { domains[v] = 1 << fixed[v]; continue; }
        for c in 0..=8 {
            let b = c + h[v];
            if (6..=11).contains(&b) && b + c <= 17 && (b != 11 || c >= 4) {
                domains[v] |= 1 << c;
            }
        }
        if domains[v] == 0 { return; }
    }
    let mut rows = Vec::with_capacity(1024);
    independent(FULL, 0, &adj, &h, &mut rows);
    if !propagate(&mut domains, &h, &rows, pure_fixed(&fixed, &h)) { return; }
    counts.optimistic += 1;
    assign(domains, &adj, &h, &rows, counts);
}

fn main() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    assert_eq!(input.len() % 32, 0);
    let mut totals = Counts::default();
    for row in input.chunks_exact(32) {
        let adj = std::array::from_fn(|v| u16::from_le_bytes([row[2 * v], row[2 * v + 1]]));
        let mut fixed = [-1; 14];
        fixed[0] = 4;
        fixed[1] = 8;
        for v in 8..12 { fixed[v] = row[20 + v] as i16; }
        inspect(adj, fixed, &mut totals);
        if totals.graphs % 50_000 == 0 { eprintln!("{totals:?}"); }
    }
    println!("{totals:?}");
    Ok(())
}
