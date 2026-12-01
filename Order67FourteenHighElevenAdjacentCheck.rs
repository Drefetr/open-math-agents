// Adjacent degree-eleven highs at independence eleven.
const ALL: u16 = (1 << 14) - 1;
const A: u16 = 0b00000011111101;
const B: u16 = ALL ^ A;

fn indices(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let v = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(v)
    })
}

fn pop(mask: u16) -> i32 {
    mask.count_ones() as i32
}

fn ceiling(d: i32) -> i32 {
    [8, 7, 7, 6, 5, 4, 3][d as usize]
}

fn collect_independent(adj: &[u16; 14], pool: u16, selected: u16, result: &mut Vec<u16>) {
    if pool == 0 {
        result.push(selected);
        return;
    }
    let first = pool & pool.wrapping_neg();
    let v = first.trailing_zeros() as usize;
    collect_independent(adj, pool ^ first, selected, result);
    collect_independent(adj, (pool ^ first) & !adj[v], selected | first, result);
}

struct Candidate {
    mask: u16,
    high_count: i32,
    cross: [i32; 14],
    high_bare_part: i32,
    excess: i32,
    shortage: i32,
}

fn check(degree: &[i32; 14], upper: &[i32; 14], v: usize, c: i32, supports: &[Candidate]) -> bool {
    let b = degree[v] + c;
    if b == 6 {
        return true;
    }
    for s in supports {
        if s.mask & (1 << v) != 0 {
            continue;
        }
        let k = s.cross[v];
        let h_lost = degree[v] - k;
        let other_excess = s.excess - (k - 2).max(0);
        let other_shortage = s.shortage - (2 - k).max(0);
        let upper_spokes = indices(s.mask).map(|i| upper[i]).sum::<i32>();
        let raw_high = s.high_bare_part + upper_spokes;
        let delta = 8 * s.high_count - upper_spokes;
        for (order, floor) in [(9, 52), (10, 63), (11, 74)] {
            let added = order - b;
            if added < h_lost || s.high_count > degree[v] + 2 * added - h_lost {
                continue;
            }
            let r = (c - (added - h_lost)).max(0);
            if r + s.high_count > order {
                continue;
            }
            let bare_excess = other_excess + (r + k - 2).max(0);
            if raw_high + 5 * (order - s.high_count) - bare_excess < floor {
                continue;
            }
            if 5 * order + 28 + s.high_count - delta - r - other_shortage < floor {
                continue;
            }
            let pure_centers = 3 * pop(s.mask & 3);
            if bare_excess + pure_centers <= 17 * order - 134 {
                return true;
            }
        }
    }
    false
}

fn projected(rows: &[u16; 6], columns: &[i32; 6], stats: &mut [u64; 2]) {
    stats[0] += 1;
    let mut adj = [0; 14];
    adj[0] = B;
    adj[1] = A;
    let initial = std::array::from_fn(|i| match i {
        0 | 1 => 4,
        2..=7 => ceiling(pop(rows[i - 2])),
        _ => ceiling(columns[i - 8]),
    });
    for (i, &row) in rows.iter().enumerate() {
        adj[i + 2] = 2 | (row << 8);
    }
    for (j, mask) in adj[8..].iter_mut().enumerate() {
        *mask = 1
            | (0..6)
                .filter(|&i| rows[i] & (1 << j) != 0)
                .fold(0, |m, i| m | (1 << (i + 2)));
    }
    let mut upper = initial;
    let degree = adj.map(pop);
    let min_a = 46 - columns.iter().filter(|&&d| d != 0).count() as i32;
    let min_b = 46 - rows.iter().filter(|&&m| m != 0).count() as i32;
    let mut masks = vec![];
    collect_independent(&adj, ALL, 0, &mut masks);
    let supports = masks
        .into_iter()
        .filter(|&mask| pop(mask) <= 11)
        .map(|mask| {
            let cross = adj.map(|m| pop(m & mask));
            Candidate {
                mask,
                high_count: pop(mask),
                cross,
                high_bare_part: indices(mask).map(|i| degree[i]).sum(),
                excess: indices(ALL ^ mask).map(|i| (cross[i] - 2).max(0)).sum(),
                shortage: indices(ALL ^ mask).map(|i| (2 - cross[i]).max(0)).sum(),
            }
        })
        .collect::<Vec<_>>();
    loop {
        let mut changed = false;
        for v in 2..14 {
            let (first, end, group_min) = if v < 8 { (2, 8, min_a) } else { (8, 14, min_b) };
            let other_upper = (first..end)
                .filter(|&i| i != v)
                .map(|i| upper[i])
                .sum::<i32>();
            let from = 0.max(6 - degree[v]).max(group_min - other_upper);
            let Some(cap) = (from..=upper[v])
                .rev()
                .find(|&c| check(&degree, &upper, v, c, &supports))
            else {
                return;
            };
            if cap < upper[v] {
                upper[v] = cap;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    stats[1] += 1;
    if stats[1] <= 3 {
        println!("domain residue {rows:?} {upper:?}");
    }
}

fn generate(rows: &mut [u16; 6], cols: &mut [i32; 6], i: usize, edges: i32, stats: &mut [u64; 2]) {
    if i == 6 {
        let row_deficit = rows.iter().map(|&r| 8 - ceiling(pop(r))).sum::<i32>();
        let col_deficit = cols.iter().map(|&d| 8 - ceiling(d)).sum::<i32>();
        if row_deficit > 2 + cols.iter().filter(|&&d| d != 0).count() as i32
            || col_deficit > 2 + rows.iter().filter(|&&m| m != 0).count() as i32
        {
            return;
        }
        projected(rows, cols, stats);
        return;
    }
    let start = if i == 0 { 0 } else { rows[i - 1] };
    let row_deficit = rows[..i].iter().map(|&r| 8 - ceiling(pop(r))).sum::<i32>();
    if row_deficit > 8 || cols.iter().map(|&d| 8 - ceiling(d)).sum::<i32>() > 8 {
        return;
    }
    for m in start..64 {
        if edges + pop(m) > 14 || row_deficit + 8 - ceiling(pop(m)) > 8 {
            continue;
        }
        let mut preceding_signature = None;
        let mut reject = false;
        for j in 0..6 {
            let signature = rows[..i].iter().fold(0, |p, r| (p << 1) | ((r >> j) & 1));
            let selected = (m >> j) & 1 == 1;
            if preceding_signature == Some((signature, false)) && selected {
                reject = true;
                break;
            }
            preceding_signature = Some((signature, selected));
        }
        if reject {
            continue;
        }
        rows[i] = m;
        for j in indices(m) {
            cols[j] += 1;
        }
        generate(rows, cols, i + 1, edges + pop(m), stats);
        for j in indices(m) {
            cols[j] -= 1;
        }
    }
}

fn main() {
    let mut stats = [0; 2];
    generate(&mut [0; 6], &mut [0; 6], 0, 0, &mut stats);
    println!(
        "{} cross matrices, {} with viable low-degree bounds",
        stats[0], stats[1]
    );
    assert_eq!(stats, [102_254, 0]);
}
