//! Exact optimistic domain projection for thirteen explicit highs and one isolate.

const W: usize = 13;
const MASKS: usize = 1 << W;
const MAXIMUM: usize = W;
const ISOLATE: usize = W + 1;
const FLOOR: [i16; 13] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 63, 74, 84];

fn empty_permutation(prefix: &[u8], order: &mut [usize; 5], at: usize, used: u8) -> bool {
    let k = prefix.len();
    if at < k {
        for i in 0..k {
            if used & (1 << i) == 0 {
                order[at] = i;
                if !empty_permutation(prefix, order, at + 1, used | (1 << i)) { return false; }
            }
        }
        return true;
    }
    let mut signatures = [0u8; 7];
    for col in 0..7 {
        for j in 0..k {
            signatures[col] = (signatures[col] << 1) | ((prefix[order[j]] >> col) & 1);
        }
    }
    signatures.sort_unstable_by(|a, b| b.cmp(a));
    let mut image = [0u8; 5];
    for col in 0..7 {
        for j in 0..k {
            image[j] |= ((signatures[col] >> (k - 1 - j)) & 1) << col;
        }
    }
    image[..k].sort_unstable();
    &image[..k] >= prefix
}

#[no_mangle]
pub unsafe extern "C" fn empty_canonical(rows: *const u8, width: usize) -> i32 {
    if rows.is_null() || width > 5 { return -1; }
    let prefix = std::slice::from_raw_parts(rows, width);
    i32::from(empty_permutation(prefix, &mut [0usize; 5], 0, 0))
}

/// Exact lexicographic check against all supplied outside automorphisms.
#[no_mangle]
pub unsafe extern "C" fn automorphism_canonical(
    rows: *const u8, width: usize, table: *const u8, maps: usize,
) -> i32 {
    if rows.is_null() || table.is_null() || width > 5 { return -1; }
    let prefix = std::slice::from_raw_parts(rows, width);
    let tables = std::slice::from_raw_parts(table, 128 * maps);
    let mut image = [0u8; 5];
    for map in 0..maps {
        for i in 0..width { image[i] = tables[map * 128 + prefix[i] as usize]; }
        image[..width].sort_unstable();
        if &image[..width] < prefix { return 0; }
    }
    1
}

/// P source is label 12, with five bare high and five low neighbors.
#[no_mangle]
pub unsafe extern "C" fn centered_p(adjacency: *const [u16; W], upper_lows: *const [u8; W]) -> i32 {
    if adjacency.is_null() || upper_lows.is_null() { return -1; }
    let a = &*adjacency;
    let caps = &*upper_lows;
    let old = usize::from(a[12]);
    if old.count_ones() != 5 || caps[12] != 5 { return -1; }
    for mask in 0..(1usize << 12) {
        let p = (mask & old).count_ones() as i16;
        let w = mask.count_ones() as i16;
        // Selected W counts and old-neighbor counts for the allowed ranks.
        let possible_rank = (p == 5 && (w == 5 || w == 6 || w == 7 || w == 8))
            || (p == 4 && w == 7);
        if !possible_rank { continue; }
        let mut independent = true;
        let (mut base, mut sum) = (0i16, 0i16);
        for v in 0..12 {
            if mask & (1 << v) != 0 {
                if mask & usize::from(a[v]) != 0 { independent = false; break; }
                base += a[v].count_ones() as i16 - 5;
                sum += i16::from(caps[v]);
            }
        }
        if !independent { continue; }
        let (mut excess, mut shortage) = (0i16, 0i16);
        for v in 0..12 {
            if mask & (1 << v) == 0 {
                let cross = (mask & usize::from(a[v])).count_ones() as i16;
                excess += (cross - 2).max(0);
                shortage += (2 - cross).max(0);
            }
        }
        for (n, want_p, want_w, z) in [(10i16,5,5,0i16), (11,5,5,1),
            (11,5,7,0), (11,5,6,1), (12,4,7,1), (12,5,7,1), (12,5,8,1)] {
            if p != want_p || w != want_w { continue; }
            let moves = n - 10;
            let lost = 5 - p;
            let r = (5 - moves + lost).max(0);
            let t = w + z;
            if t > (n-r).min(5 + 2*moves-lost) { continue; }
            let raw = FLOOR[n as usize] + excess + (p+r-2).max(0)
                - (5*n + base + 3*z);
            let mark = FLOOR[n as usize] + 8*w + shortage + 2*(1-z)
                - (5*n + 28 + t-r);
            if sum >= raw.max(mark) { return 1; }
        }
    }
    0
}

struct Support {
    mask: usize,
    width: i16,
    base: i16,
    excess: i16,
    shortage: i16,
    cross: [i16; W],
}

fn support_contexts(adjacency: &[u16; W], degrees: &[i16; W]) -> Vec<Support> {
    let mut independent = [false; MASKS];
    independent[0] = true;
    let mut contexts = Vec::new();
    for mask in 0..MASKS {
        if mask != 0 {
            let v = mask.trailing_zeros() as usize;
            let tail = mask ^ (1 << v);
            independent[mask] = independent[tail] && usize::from(adjacency[v]) & tail == 0;
        }
        if !independent[mask] {
            continue;
        }
        let mut row = Support {
            mask,
            width: mask.count_ones() as i16,
            base: 0,
            excess: 0,
            shortage: 0,
            cross: [0; W],
        };
        for v in 0..W {
            if mask & (1 << v) != 0 {
                row.base += degrees[v] - 5;
            } else {
                let q = (mask & usize::from(adjacency[v])).count_ones() as i16;
                row.cross[v] = q;
                row.excess += (q - 2).max(0);
                row.shortage += (2 - q).max(0);
            }
        }
        contexts.push(row);
    }
    contexts.sort_unstable_by_key(|r| -r.width);
    contexts
}

fn possible(contexts: &[Support], sums: &[i16; MASKS], source: usize, degree: i16, low: i16) -> bool {
    let top_order = 12;
    let first_order = if source == MAXIMUM { top_order } else { (degree + low).max(9) };
    let other_isolates = if source == ISOLATE { 0 } else { 1 };
    for row in contexts {
        let kept = if source < W {
            if row.mask & (1 << source) != 0 {
                continue;
            }
            row.cross[source]
        } else {
            0
        };
        let loss = degree - kept;
        let mut other_excess = row.excess;
        let mut other_shortage = row.shortage;
        if source < W {
            other_excess -= (kept - 2).max(0);
            other_shortage -= (2 - kept).max(0);
        }
        let grade_sum = row.base + sums[row.mask];
        for order in first_order..=top_order {
            let moves = order - degree - low;
            if moves < loss {
                continue;
            }
            let (kept_low, max_width, max_marks, center) = if source == MAXIMUM {
                (0, order, 1, 0)
            } else {
                let retained = (low - moves + loss).max(0);
                (retained, (order - retained).min(degree + 2 * moves - loss),
                 other_isolates.min(2 * moves), (kept + retained - 2).max(0))
            };
            let max_marks = max_marks.min(max_width - row.width);
            if max_marks < 0 {
                continue;
            }
            // At fixed support, each additional isolate adds three units
            // to the raw cap and removes two shortages from the marked cap.
            let z = max_marks;
            let f = FLOOR[order as usize];
            if f + other_excess + center <= 5 * order + grade_sum + 3 * z
                && f + 8 * row.width + other_shortage + 2 * (other_isolates - z)
                    <= 5 * order + 28 + row.width + z - kept_low + sums[row.mask]
            {
                return true;
            }
        }
    }
    false
}

fn low_sums(caps: &[i16; W], sums: &mut [i16; MASKS]) {
    for mask in 1..MASKS {
        let v = mask.trailing_zeros() as usize;
        sums[mask] = caps[v] + sums[mask ^ (1 << v)];
    }
}

/// The caller supplies thirteen adjacency rows, thirteen nonnegative upper low
/// labels, a nonmark root index and thirteen writable bytes. The result counts
/// the passed maximum, isolate, root and fixed-point tests, in that order.
#[no_mangle]
pub unsafe extern "C" fn project(
    adjacency: *const [u16; W],
    upper_lows: *const [u8; W],
    root: usize,
    output: *mut [u8; W],
) -> i32 {
    if adjacency.is_null() || upper_lows.is_null() || output.is_null() || root >= W {
        return -1;
    }
    let adjacency = &*adjacency;
    let upper_lows = &*upper_lows;
    let output = &mut *output;
    output.fill(0);
    let degrees = adjacency.map(|mask| mask.count_ones() as i16);
    let mut caps = upper_lows.map(i16::from);
    if caps.iter().any(|c| *c > 7) || degrees.iter().any(|h| *h > 10) || degrees[root] + caps[root] != 10 {
        return -1;
    }
    let contexts = support_contexts(adjacency, &degrees);
    let mut sums = [0; MASKS];
    low_sums(&caps, &mut sums);
    if !possible(&contexts, &sums, MAXIMUM, 0, 0) {
        return 0;
    }
    if !possible(&contexts, &sums, ISOLATE, 0, 8) {
        return 1;
    }
    if !possible(&contexts, &sums, root, degrees[root], caps[root]) {
        return 2;
    }
    let mut domains = std::array::from_fn::<u8, W, _>(|v| {
        let lo = if v == root { caps[v] } else { (6 - degrees[v]).max(0) };
        let mut labels = 0;
        for c in lo..=caps[v] {
            labels |= 1 << c;
        }
        labels
    });
    loop {
        let mut changed = false;
        for v in 0..W {
            let old = domains[v];
            let mut next = 0;
            for c in 0..=caps[v] {
                if old & (1 << c) != 0
                    && (degrees[v] + c == 6 || possible(&contexts, &sums, v, degrees[v], c))
                {
                    next |= 1 << c;
                }
            }
            if next == 0 {
                return 3;
            }
            domains[v] = next;
            changed |= old != next;
        }
        if !changed {
            *output = domains;
            return 4;
        }
        for v in 0..W {
            caps[v] = (7 - domains[v].leading_zeros()) as i16;
        }
        low_sums(&caps, &mut sums);
        if !possible(&contexts, &sums, MAXIMUM, 0, 0)
            || !possible(&contexts, &sums, ISOLATE, 0, 8)
        {
            return 3;
        }
    }
}
