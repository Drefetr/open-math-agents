use std::io::{self, BufRead, BufReader, Read};

const FULL: u16 = (1 << 14) - 1;
const FLOOR: [i16; 5] = [52, 63, 74, 84, 95];
const PROBE_ORDER: [usize; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];

#[derive(Clone, Copy)]
struct Root {
    chosen: u16,
    retained: i16,
    triple: u16,
    order: i16,
}

fn indices(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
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
        let excess = indices(FULL ^ chosen)
            .map(|v| (crossings[v] as i16 - 2).max(0))
            .sum();
        let shortage = indices(FULL ^ chosen)
            .map(|v| (2 - crossings[v] as i16).max(0))
            .sum();
        Self {
            chosen,
            t: chosen.count_ones() as i16,
            raw_high: indices(chosen).map(|v| h[v]).sum(),
            excess,
            shortage,
            crossings,
        }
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

fn pure(bare: i16, low: i16) -> bool {
    matches!((bare, low), (9, 8) | (10, 7) | (11, 6))
}

fn pure_costs(labels: &[i16; 14], h: &[i16; 14]) -> [i16; 14] {
    std::array::from_fn(|v| {
        let c = labels[v];
        let b = c + h[v];
        if pure(b, c) {
            14 - b
        } else {
            0
        }
    })
}

fn low_sum(rows: &[Row], c: &[i16; 14]) -> Vec<i16> {
    rows.iter()
        .map(|row| indices(row.chosen).map(|v| c[v]).sum())
        .collect()
}

fn probe(
    v: usize,
    c: i16,
    h: i16,
    rows: &[Row],
    sums: &[i16],
    pure: &[i16; 14],
    root: Root,
    first: bool,
) -> Option<i16> {
    let b = c + h;
    if b < 7 {
        return Some(0);
    }
    let mut best = None;
    for (row, &sum) in rows.iter().zip(sums) {
        if row.chosen & (1 << v) != 0 || (v == 0 && row.chosen != root.chosen) {
            continue;
        }
        let seen = row.crossings[v] as i16;
        let lost = h - seen;
        let ordinary: i16 = indices(row.chosen).map(|v| pure[v]).sum();
        let first_order = 9.max(b + lost).max(row.t);
        let outside_excess = row.excess - (seen - 2).max(0);
        let outside_shortage = row.shortage - (2 - seen).max(0);
        for n in first_order..=13 {
            if v == 0 && n != root.order {
                continue;
            }
            let moves = n - b;
            if row.t > h + 2 * moves - lost {
                continue;
            }
            let r = if v == 0 {
                root.retained
            } else {
                (c - moves + lost).max(0)
            };
            if row.t + r > n {
                continue;
            }
            let triple_excess =
                i16::from(root.triple != 0 && row.chosen & root.triple == root.triple);
            let extra = outside_excess + (seen + r - 2).max(0) + triple_excess;
            if ordinary + extra > 17 * n - 134 {
                continue;
            }
            let floor = FLOOR[(n - 9) as usize];
            let slack = (sum + row.raw_high + 5 * (n - row.t) - extra - floor)
                .min(17 * n - 134 - ordinary - extra);
            let cap = 5 * n + 28 - 7 * row.t - r + sum - floor;
            if slack < 0 || cap < outside_shortage {
                continue;
            }
            let f = (r - cap.min(slack + outside_shortage)).max(0);
            best = Some(best.map_or(f, |value: i16| value.min(f)));
            if first || f == 0 {
                return best;
            }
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

fn propagate(
    domains: &mut [u16; 14],
    h: &[i16; 14],
    rows: &[Row],
    pure: &[i16; 14],
    root: Root,
) -> bool {
    loop {
        let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
        let sums = low_sum(rows, &upper);
        let mut changed = false;
        for v in PROBE_ORDER {
            let keep = indices(domains[v])
                .filter(|&c| probe(v, c as i16, h[v], rows, &sums, pure, root, true).is_some())
                .fold(0u16, |mask, c| mask | (1 << c));
            if keep == 0 {
                return false;
            }
            if keep != domains[v] {
                domains[v] = keep;
                changed = true;
            }
        }
        if !changed {
            return true;
        }
    }
}

fn assign(
    domains: [u16; 14],
    adj: &[u16; 14],
    h: &[i16; 14],
    rows: &[Row],
    root: Root,
    counts: &mut Counts,
) {
    if let Some(v) = (0..14)
        .filter(|&v| domains[v].count_ones() > 1)
        .min_by_key(|&v| domains[v].count_ones())
    {
        for tag in indices(domains[v]) {
            let mut next = domains;
            next[v] = 1 << tag;
            let pinned = next.map(|mask| {
                if mask.count_ones() == 1 {
                    mask.trailing_zeros() as i16
                } else {
                    -1
                }
            });
            if propagate(&mut next, h, rows, &pure_costs(&pinned, h), root) {
                assign(next, adj, h, rows, root, counts);
            }
        }
        return;
    }
    counts.labels += 1;
    let c = domains.map(|mask| mask.trailing_zeros() as i16);
    let pure = pure_costs(&c, h);
    let sums = low_sum(rows, &c);
    let mut f = [0; 14];
    for v in PROBE_ORDER {
        let Some(bound) = probe(v, c[v], h[v], rows, &sums, &pure, root, false) else {
            return;
        };
        f[v] = bound;
    }
    counts.typed += 1;
    if c.iter().sum::<i16>() + 4 * f.iter().sum::<i16>() <= 265 {
        counts.incidence += 1;
        let (private, residual) = match root.order {
            12 => (2, 3),
            13 => (1, 0),
            _ => unreachable!(),
        };
        let demand: i16 = (1..14)
            .map(|v| (f[v] - private * ((root.chosen >> v) & 1) as i16).max(0))
            .sum();
        let capacity =
            5 * (root.order - root.chosen.count_ones() as i16) - root.retained + residual;
        if demand <= capacity {
            counts.cover += 1;
            println!("{{\"adjacency\":{adj:?},\"c\":{c:?},\"F\":{f:?},\"selected\":{},\"retained\":{},\"order\":{},\"triple\":{}}}",
                root.chosen, root.retained, root.order, root.triple);
        }
    }
}

// At a (11,6) root, an old (10,7) must use p with four, six,
// or eight W vertices at orders eleven, twelve, or thirteen.
fn old_a_pass(adj: &[u16; 14], h: &[i16; 14], fixed: &[i16; 14], domains: &[u16; 14]) -> bool {
    let old = adj[0];
    let w = FULL ^ (old | 1);
    let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
    let grade = std::array::from_fn::<_, 14, _>(|v| h[v] + upper[v]);
    let deficit = upper.map(|c| 8 - c);
    for a in indices(old).filter(|&v| fixed[v] == 7 && h[v] == 3) {
        let required = adj[a] & w;
        let optional = w ^ required;
        let mut rest = optional;
        let mut feasible = false;
        loop {
            let high_set = required | rest;
            let size = high_set.count_ones();
            if (size == 4 || size == 6 || size == 8)
                && indices(high_set).all(|v| adj[v] & high_set == 0)
            {
                let (raw_floor, deficit_cap) = match size {
                    4 => (40, 6),
                    6 => (54, 4),
                    8 => (69, 1),
                    _ => unreachable!(),
                };
                let low = indices(high_set).map(|v| deficit[v]).sum::<i16>();
                let raw = indices(high_set).map(|v| grade[v]).sum::<i16>();
                if low <= deficit_cap && raw >= raw_floor {
                    let support = high_set | 1;
                    let mut excess = 0;
                    let mut shortage = 0;
                    for v in indices(FULL ^ support ^ (1 << a)) {
                        let count = (adj[v] & support).count_ones() as i16;
                        excess += (count - 2).max(0);
                        shortage += (2 - count).max(0);
                    }
                    feasible = low + shortage <= deficit_cap && raw >= raw_floor + excess;
                    if feasible {
                        break;
                    }
                }
            }
            if rest == 0 {
                break;
            }
            rest = (rest - 1) & optional;
        }
        if !feasible {
            return false;
        }
    }
    true
}

fn inspect(adj: [u16; 14], fixed: [i16; 14], root: Root, counts: &mut Counts) {
    counts.graphs += 1;
    let h = adj.map(|a| a.count_ones() as i16);
    let mut domains = [0; 14];
    for v in 0..14 {
        if fixed[v] >= 0 {
            domains[v] = 1 << fixed[v];
            continue;
        }
        for c in 0..=8 {
            let b = c + h[v];
            if (6..=11).contains(&b) && b + c <= 17 && (b != 11 || c == 6) {
                domains[v] |= 1 << c;
            }
        }
        if domains[v] == 0 {
            return;
        }
    }
    if root.order == 12 && !old_a_pass(&adj, &h, &fixed, &domains) {
        return;
    }
    let mut rows = Vec::with_capacity(1024);
    independent(FULL, 0, &adj, &h, &mut rows);
    if !propagate(&mut domains, &h, &rows, &pure_costs(&fixed, &h), root) {
        return;
    }
    counts.optimistic += 1;
    assign(domains, &adj, &h, &rows, root, counts);
}

fn main() -> io::Result<()> {
    let mut input = BufReader::with_capacity(46 * 8192, io::stdin().lock());
    let mut totals = Counts::default();
    let mut row = [0; 46];
    while !input.fill_buf()?.is_empty() {
        input.read_exact(&mut row)?;
        let adj = std::array::from_fn(|v| u16::from_le_bytes([row[2 * v], row[2 * v + 1]]));
        let fixed = std::array::from_fn(|v| row[28 + v] as i16 - 1);
        let chosen = u16::from_le_bytes([row[42], row[43]]);
        let added = chosen & !adj[0];
        let triple = if row[45] == 12
            && row[44] == 5
            && added.count_ones() == 2
            && indices(added).all(|v| pure(fixed[v] + adj[v].count_ones() as i16, fixed[v]))
        {
            added | 1
        } else {
            0
        };
        let root = Root {
            chosen,
            retained: row[44] as i16,
            triple,
            order: row[45] as i16,
        };
        inspect(adj, fixed, root, &mut totals);
        if totals.graphs % 1_000_000 == 0 {
            eprintln!("Screened {} six-spoke root projections", totals.graphs);
        }
    }
    let Counts {
        graphs,
        optimistic,
        labels,
        typed,
        incidence,
        cover,
    } = totals;
    println!(
        r#"{{"graphs":{graphs},"optimistic":{optimistic},"labels":{labels},"typed":{typed},"incidence":{incidence},"cover":{cover}}}"#
    );
    Ok(())
}
