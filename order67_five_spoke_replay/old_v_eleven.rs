use std::io::{self, BufRead, BufReader, Read};

const FULL: u16 = (1 << 14) - 1;
const MARK: usize = 1;
const MARK_SUPPORT: u16 = 1 | (15 << 7);
const FLOORS: [i16; 5] = [52, 63, 74, 84, 95];
const PROBE_ORDER: [usize; 14] = [1, 0, 7, 8, 9, 10, 11, 12, 13, 2, 3, 4, 5, 6];

fn indices(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

#[derive(Clone, Copy)]
struct Support {
    mask: u16,
    high_count: i16,
    high_degree_sum: i16,
    excess: i16,
    shortage: i16,
    contacts: [u8; 14],
    intrinsic_cost: i16,
}

impl Support {
    fn new(mask: u16, adj: &[u16; 14], high_degree: &[i16; 14], costs: &[i16; 14]) -> Self {
        let contacts = adj.map(|edges| (edges & mask).count_ones() as u8);
        let mut excess = 0;
        let mut shortage = 0;
        for v in indices(FULL ^ mask) {
            let difference = contacts[v] as i16 - 2;
            excess += difference.max(0);
            shortage += (-difference).max(0);
        }
        Self {
            mask,
            high_count: mask.count_ones() as i16,
            high_degree_sum: indices(mask).map(|v| high_degree[v]).sum(),
            excess,
            shortage,
            contacts,
            intrinsic_cost: indices(mask).map(|v| costs[v]).sum(),
        }
    }
}

fn independent(
    available: u16,
    chosen: u16,
    adj: &[u16; 14],
    high_degree: &[i16; 14],
    costs: &[i16; 14],
    supports: &mut Vec<Support>,
) {
    if available == 0 {
        supports.push(Support::new(chosen, adj, high_degree, costs));
        return;
    }
    let vertex = available.trailing_zeros() as usize;
    let bit = 1 << vertex;
    let rest = available ^ bit;
    independent(rest, chosen, adj, high_degree, costs, supports);
    independent(
        rest & !adj[vertex],
        chosen | bit,
        adj,
        high_degree,
        costs,
        supports,
    );
}

fn probe(vertex: usize, low: i16, high: i16, supports: &[Support], sums: &[i16]) -> bool {
    let bare = low + high;
    if bare < 7 {
        return true;
    }
    for (support, &sum) in supports.iter().zip(sums) {
        if support.mask & (1 << vertex) != 0 || vertex == MARK && support.mask != MARK_SUPPORT {
            continue;
        }
        let kept_high = support.contacts[vertex] as i16;
        let lost_high = high - kept_high;
        let first_order = 9.max(bare + lost_high).max(support.high_count);
        let outside_excess = support.excess - (kept_high - 2).max(0);
        let outside_shortage = support.shortage - (2 - kept_high).max(0);
        for order in first_order..=13 {
            if vertex == MARK && order != 11 {
                continue;
            }
            let moves = order - bare;
            let kept_low = (low - moves + lost_high).max(0);
            let t = support.high_count;
            if t > high + 2 * moves - lost_high || t + kept_low > order {
                continue;
            }
            let excess = outside_excess + (kept_high + kept_low - 2).max(0);
            if support.intrinsic_cost + excess > 17 * order - 134 {
                continue;
            }
            let floor = FLOORS[(order - 9) as usize];
            let effective = support.high_degree_sum + sum + 5 * (order - t) - excess;
            let capped = 5 * order + 28 - 7 * t - kept_low + sum - outside_shortage;
            if effective >= floor && capped >= floor {
                return true;
            }
        }
    }
    false
}

fn propagate(mut domains: [u16; 14], high: &[i16; 14], supports: &[Support]) -> bool {
    loop {
        let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
        let sums: Vec<i16> = supports
            .iter()
            .map(|support| indices(support.mask).map(|v| upper[v]).sum())
            .collect();
        let mut changed = false;
        for vertex in PROBE_ORDER {
            let mut keep = 0;
            for low in indices(domains[vertex]) {
                if probe(vertex, low as i16, high[vertex], supports, &sums) {
                    keep |= 1 << low;
                }
            }
            if keep == 0 {
                return false;
            }
            changed |= keep != domains[vertex];
            domains[vertex] = keep;
        }
        if !changed {
            return true;
        }
    }
}

fn inspect(adj: [u16; 14], fixed: [i16; 14]) -> bool {
    let high = adj.map(|edges| edges.count_ones() as i16);
    let mut domains = [0; 14];
    for vertex in 0..14 {
        if fixed[vertex] >= 0 {
            domains[vertex] = 1 << fixed[vertex];
            continue;
        }
        for low in 0..=8 {
            let bare = low + high[vertex];
            let allowed_eleven = bare != 11 || low >= 5 && !(vertex < 7 && low == 6);
            if (6..=11).contains(&bare) && bare + low <= 17 && allowed_eleven {
                domains[vertex] |= 1 << low;
            }
        }
        if domains[vertex] == 0 {
            return false;
        }
    }
    // Only pinned envelope-seventeen types are charged as pure anchors.
    let costs = std::array::from_fn(|v| match (fixed[v], high[v]) {
        (8, 1) | (7, 3) | (6, 5) => 14 - fixed[v] - high[v],
        _ => 0,
    });
    let mut supports = Vec::with_capacity(1024);
    independent(FULL, 0, &adj, &high, &costs, &mut supports);
    propagate(domains, &high, &supports)
}

fn main() -> io::Result<()> {
    let mut input = BufReader::with_capacity(32 * 8192, io::stdin().lock());
    let mut graphs = 0u64;
    let mut optimistic = 0u64;
    let mut record = [0u8; 32];
    while !input.fill_buf()?.is_empty() {
        input.read_exact(&mut record)?;
        let adj = std::array::from_fn(|v| u16::from_le_bytes([record[2 * v], record[2 * v + 1]]));
        let mut fixed = [-1; 14];
        fixed[0] = 5;
        fixed[MARK] = 8;
        for v in 7..11 {
            fixed[v] = record[21 + v] as i16;
        }
        graphs += 1;
        optimistic += u64::from(inspect(adj, fixed));
    }
    println!(r#"{{"graphs":{graphs},"optimistic":{optimistic}}}"#);
    Ok(())
}
