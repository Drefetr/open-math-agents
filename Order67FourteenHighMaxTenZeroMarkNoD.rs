//! Optimistic terminal-rank projection and rooted census for fourteen zero-mark highs.

const WIDTH: usize = 14;
const MAXIMUM: usize = WIDTH;
const ROOT: usize = WIDTH - 1;
const FULL: u16 = (1 << WIDTH) - 1;
const FLOOR: [i16; 13] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 63, 74, 84];

struct Support {
    mask: usize,
    width: i16,
    base: i16,
    low: i16,
    excess: i16,
    shortage: i16,
    cross: [i16; WIDTH],
}

fn supports(adjacency: &[u16; WIDTH], degrees: &[i16; WIDTH]) -> Vec<Support> {
    let mut subsets = vec![(0usize, 0i16, 0i16)];
    for v in 0..WIDTH {
        for i in 0..subsets.len() {
            let (mask, width, base) = subsets[i];
            if mask & usize::from(adjacency[v]) == 0 {
                subsets.push((mask | 1 << v, width + 1, base + degrees[v] - 5));
            }
        }
    }
    let mut rows = Vec::with_capacity(subsets.len());
    for (mask, width, base) in subsets {
        let mut row = Support {
            mask,
            width,
            base,
            low: 0,
            excess: 0,
            shortage: 0,
            cross: [0; WIDTH],
        };
        for v in 0..WIDTH {
            if mask & (1 << v) == 0 {
                let q = (mask & usize::from(adjacency[v])).count_ones() as i16;
                row.cross[v] = q;
                row.excess += (q - 2).max(0);
                row.shortage += (2 - q).max(0);
            }
        }
        rows.push(row);
    }
    rows.sort_unstable_by_key(|row| -row.width);
    rows
}

fn possible(rows: &[Support], source: usize, h: i16, c: i16) -> bool {
    if source == MAXIMUM {
        return rows.iter().any(|row| {
            row.width <= 12
                && 84 + row.excess <= 60 + row.base + row.low
                && 84 + 7 * row.width + row.shortage <= 88 + row.low
        });
    }
    for row in rows {
        if row.mask & (1 << source) != 0 {
            continue;
        }
        let kept = row.cross[source];
        let loss = h - kept;
        let excess = row.excess - (kept - 2).max(0);
        let shortage = row.shortage - (2 - kept).max(0);
        let grade = row.base + row.low;
        for order in (h + c).max(9)..=12 {
            let moves = order - h - c;
            if moves < loss {
                continue;
            }
            let retained = (c - moves + loss).max(0);
            if row.width > (order - retained).min(h + 2 * moves - loss) {
                continue;
            }
            let floor = FLOOR[order as usize];
            if floor + excess + (kept + retained - 2).max(0) <= 5 * order + grade
                && floor + 7 * row.width + shortage + retained <= 5 * order + 28 + row.low
            {
                return true;
            }
        }
    }
    false
}

fn low_sums(caps: &[i16; WIDTH], rows: &mut [Support]) {
    for row in rows {
        let mut mask = row.mask;
        row.low = 0;
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            row.low += caps[v];
            mask &= mask - 1;
        }
    }
}

fn global_rank(
    adjacency: &[u16; WIDTH],
    grades: &[i16; WIDTH],
    caps: &[i16; WIDTH],
    chosen: u16,
    mut eligible: u16,
    width: i16,
    grade_sum: i16,
    deficit: i16,
) -> bool {
    // Every grade ten costs at least two units of deficit, so a width
    // through five has grade-minus-five sum at most 22 against 24.
    if width + (eligible.count_ones() as i16) < 6 {
        return false;
    }
    if width >= 6 && grade_sum >= 24 {
        let mut excess = 0;
        let mut shortage = deficit;
        let mut remaining = ((1u16 << WIDTH) - 1) ^ chosen;
        while remaining != 0 {
            let v = remaining.trailing_zeros() as usize;
            remaining &= remaining - 1;
            let crosses = (adjacency[v] & chosen).count_ones() as i16;
            excess += (crosses - 2).max(0);
            shortage += (2 - crosses).max(0);
        }
        if grade_sum >= 24 + excess && shortage <= 4 {
            return true;
        }
    }
    if width == 12 {
        return false;
    }
    while eligible != 0 {
        let v = eligible.trailing_zeros() as usize;
        eligible &= eligible - 1;
        let next_deficit = deficit + 7 - caps[v];
        if next_deficit <= 4
            && global_rank(
                adjacency,
                grades,
                caps,
                chosen | 1 << v,
                eligible & !adjacency[v],
                width + 1,
                grade_sum + grades[v] - 5,
                next_deficit,
            )
        {
            return true;
        }
    }
    false
}

fn root_p_extension(
    adjacency: &[u16; WIDTH],
    caps: &[i16; WIDTH],
    chosen: u16,
    mut eligible: u16,
    additions: u32,
    mut budget: i16,
) -> bool {
    if additions == 0 {
        let mut omitted = FULL & !(chosen | (1 << ROOT));
        while omitted != 0 {
            let v = omitted.trailing_zeros() as usize;
            omitted &= omitted - 1;
            let crossings = (adjacency[v] & chosen).count_ones() as i16;
            budget -= (2 - crossings).max(0);
            if budget < 0 {
                return false;
            }
        }
        return true;
    }
    while eligible.count_ones() >= additions {
        let v = eligible.trailing_zeros() as usize;
        eligible &= eligible - 1;
        let next_budget = budget - (7 - caps[v]);
        if next_budget >= 0
            && root_p_extension(
                adjacency,
                caps,
                chosen | 1 << v,
                eligible & !adjacency[v],
                additions - 1,
                next_budget,
            )
        {
            return true;
        }
    }
    false
}

fn root_p_from_old(
    adjacency: &[u16; WIDTH],
    caps: &[i16; WIDTH],
    retained: u16,
    mut eligible: u16,
    ranks: &[(u32, i16)],
) -> bool {
    let mut remaining = retained;
    let mut deficit = 0;
    while remaining != 0 {
        let v = remaining.trailing_zeros() as usize;
        remaining &= remaining - 1;
        if adjacency[v] & retained != 0 {
            return false;
        }
        deficit += 7 - caps[v];
        eligible &= !adjacency[v];
    }
    ranks.iter().any(|&(additions, budget)| {
        deficit <= budget
            && root_p_extension(
                adjacency,
                caps,
                retained,
                eligible,
                additions,
                budget - deficit,
            )
    })
}

fn root_p_rank(adjacency: &[u16; WIDTH], caps: &[i16; WIDTH]) -> bool {
    let old = adjacency[ROOT];
    let outside = FULL & !(old | (1 << ROOT));
    // For an independent chosen set of width w with p old highs and r old
    // lows retained, the off-center cut has 13 - w columns. The raw slack
    // and marked slack are both 5 * order + 28 - floor - r - deficit - shortage.
    // Each entry is (outside entrants, deficit + off-center shortage cap).
    // With all five old highs, X has width five, XI widths six or seven,
    // and XII widths eight or nine. With four old highs, XI has width six
    // and XII width eight. The raw grade bound excludes the smaller widths;
    // the XII retained-low budget excludes losing two old highs.
    if root_p_from_old(
        adjacency,
        caps,
        old,
        outside,
        &[(0, 10), (1, 5), (2, 5), (3, 1), (4, 1)],
    ) {
        return true;
    }
    let mut drop_options = old;
    while drop_options != 0 {
        let dropped = 1 << drop_options.trailing_zeros();
        drop_options &= drop_options - 1;
        if root_p_from_old(adjacency, caps, old ^ dropped, outside, &[(2, 4), (4, 0)]) {
            return true;
        }
    }
    false
}

#[no_mangle]
/// The caller provides fourteen adjacency rows and fourteen writable domain bytes.
pub unsafe extern "C" fn project(adjacency: *const [u16; WIDTH], output: *mut [u8; WIDTH]) -> i32 {
    if adjacency.is_null() || output.is_null() {
        return -1;
    }
    project_graph(&*adjacency, &mut *output, false)
}

#[no_mangle]
/// The distinguished maximum-high-degree vertex is fixed at `(10,5)`.
pub unsafe extern "C" fn project_root_p(
    adjacency: *const [u16; WIDTH],
    output: *mut [u8; WIDTH],
) -> i32 {
    if adjacency.is_null() || output.is_null() {
        return -1;
    }
    project_graph(&*adjacency, &mut *output, true)
}

fn project_graph(adjacency: &[u16; WIDTH], output: &mut [u8; WIDTH], root_p: bool) -> i32 {
    output.fill(0);
    let degree = adjacency.map(|mask| mask.count_ones() as i16);
    if degree.iter().any(|&h| h > 10)
        || (root_p && (degree[ROOT] != 5 || degree.iter().any(|&h| h > 5)))
    {
        return -1;
    }
    let mut caps = degree.map(|h| if h < 5 { 7.min(9 - h) } else { 10 - h });
    if root_p && !root_p_rank(adjacency, &caps) {
        return 0;
    }
    let grades = std::array::from_fn(|v| degree[v] + caps[v]);
    if !global_rank(adjacency, &grades, &caps, 0, (1 << WIDTH) - 1, 0, 0, 0) {
        return 0;
    }
    let mut domains = std::array::from_fn::<u8, WIDTH, _>(|v| {
        if root_p && v == ROOT {
            return 1 << 5;
        }
        let mut labels = 0;
        for c in (6 - degree[v]).max(0)..=caps[v] {
            labels |= 1 << c;
        }
        labels
    });
    let mut rows = supports(adjacency, &degree);
    loop {
        low_sums(&caps, &mut rows);
        if !possible(&rows, MAXIMUM, 0, 0) {
            return 1;
        }
        if !(0..WIDTH).any(|v| degree[v] + caps[v] == 10 && possible(&rows, v, degree[v], caps[v]))
        {
            return 1;
        }
        let mut changed = false;
        let mut grade_ten = false;
        for v in 0..WIDTH {
            let old = domains[v];
            let mut next = 0;
            for c in 0..=caps[v] {
                if old & (1 << c) != 0 && (degree[v] + c == 6 || possible(&rows, v, degree[v], c)) {
                    next |= 1 << c;
                    grade_ten |= degree[v] + c == 10;
                }
            }
            if next == 0 {
                return 1;
            }
            domains[v] = next;
            changed |= old != next;
        }
        if !grade_ten {
            return 1;
        }
        if !changed {
            *output = domains;
            return 2;
        }
        for v in 0..WIDTH {
            caps[v] = (7 - domains[v].leading_zeros()) as i16;
        }
    }
}

type Progress = extern "C" fn(*const [u64; 4]);
type Candidate = extern "C" fn(*const [u16; WIDTH], *const [u8; WIDTH]) -> i32;

fn smaller_empty_prefix(prefix: &[u8], remaining_rows: u8, column_blocks: &[u8]) -> bool {
    if remaining_rows == 0 {
        return false;
    }
    let target = u16::from(prefix[prefix.len() - remaining_rows.count_ones() as usize]);
    let mut choices = remaining_rows;
    let mut previous_row = None;
    while choices != 0 {
        let choice = choices.trailing_zeros() as usize;
        choices &= choices - 1;
        let row = prefix[choice];
        if previous_row == Some(row) {
            continue;
        }
        previous_row = Some(row);

        let mut image = 0u16;
        let mut offset = 0;
        let mut next_blocks = [0u8; 8];
        let mut block_count = 0;
        for &block in column_blocks {
            let ones = block & row;
            let zeros = block ^ ones;
            image |= ((1u16 << ones.count_ones()) - 1) << offset;
            offset += block.count_ones();
            for part in [ones, zeros] {
                if part != 0 {
                    next_blocks[block_count] = part;
                    block_count += 1;
                }
            }
        }
        if image < target
            || (image == target
                && smaller_empty_prefix(
                    prefix,
                    remaining_rows ^ (1 << choice),
                    &next_blocks[..block_count],
                ))
        {
            return true;
        }
    }
    false
}

struct Group<'a> {
    outside: &'a [u8],
    neighbors: &'a [u8],
    automorphisms: &'a [u8],
    peak: usize,
    root_p: bool,
    empty_full_symmetry: bool,
    progress: Progress,
    candidate: Candidate,
}

impl Group<'_> {
    fn canonical(&self, prefix: &[u8]) -> bool {
        // For each possible row order, the smallest next mask packs ones in
        // the least significant bits of each block of columns still tied on
        // earlier rows. Only equality with the prefix needs another step.
        // Minimizing over row orders is equivalent to sorting the image of
        // the row multiset under each column permutation.
        if self.empty_full_symmetry {
            return !smaller_empty_prefix(prefix, (1 << prefix.len()) - 1, &[u8::MAX]);
        }
        let mut image = [0u8; WIDTH];
        let image = &mut image[..prefix.len()];
        for table in self.automorphisms.chunks_exact(1 << self.outside.len()) {
            for (i, &row) in prefix.iter().enumerate() {
                image[i] = table[usize::from(row)];
            }
            image.sort_unstable();
            if &*image < prefix {
                return false;
            }
        }
        true
    }

    fn geometry(&self, pattern: &[u8]) -> [u16; WIDTH] {
        let mut graph = [0u16; WIDTH];
        for (i, &row) in pattern.iter().enumerate() {
            graph[i] = (u16::from(row) << self.peak) | (1 << (WIDTH - 1));
        }
        for (j, &row) in self.outside.iter().enumerate() {
            let mut mask = u16::from(row) << self.peak;
            for (i, &spoke) in pattern.iter().enumerate() {
                if spoke & (1 << j) != 0 {
                    mask |= 1 << i;
                }
            }
            graph[self.peak + j] = mask;
        }
        graph[WIDTH - 1] = (1 << self.peak) - 1;
        graph
    }

    fn visit(
        &self,
        prefix: &mut [u8; WIDTH],
        depth: usize,
        first: usize,
        counts: &mut [u64; 4],
    ) -> bool {
        if depth == self.peak {
            counts[0] += 1;
            if counts[0] % 100_000 == 0 {
                (self.progress)(counts);
            }
            let graph = self.geometry(&prefix[..depth]);
            if graph
                .iter()
                .any(|row| row.count_ones() as usize > self.peak)
            {
                return true;
            }
            counts[1] += 1;
            let mut domains = [0u8; WIDTH];
            let stage = project_graph(&graph, &mut domains, self.root_p);
            if stage >= 1 {
                counts[2] += 1;
            }
            if stage == 2 {
                counts[3] += 1;
                return (self.candidate)(&graph, &domains) == 0;
            }
            return stage >= 0;
        }
        for index in first..self.neighbors.len() {
            prefix[depth] = self.neighbors[index];
            if self.canonical(&prefix[..=depth]) && !self.visit(prefix, depth + 1, index, counts) {
                return false;
            }
        }
        true
    }
}

#[no_mangle]
/// The caller provides the outside adjacency rows, independent neighborhood masks,
/// and a contiguous table for each nonidentity outside automorphism. The callbacks
/// are invoked only while their borrowed graph, domains and counters are live.
pub unsafe extern "C" fn scan_group(
    outside: *const u8,
    neighbors: *const u8,
    automorphisms: *const u8,
    depth: usize,
    neighbor_count: usize,
    map_count: usize,
    counts: *mut [u64; 4],
    progress: Progress,
    candidate: Candidate,
) -> i32 {
    scan_group_with_mode(
        outside,
        neighbors,
        automorphisms,
        depth,
        neighbor_count,
        map_count,
        counts,
        progress,
        candidate,
        false,
    )
}

#[no_mangle]
/// Scan degree-five outside groups with the distinguished vertex fixed at `(10,5)`.
pub unsafe extern "C" fn scan_group_root_p(
    outside: *const u8,
    neighbors: *const u8,
    automorphisms: *const u8,
    depth: usize,
    neighbor_count: usize,
    map_count: usize,
    counts: *mut [u64; 4],
    progress: Progress,
    candidate: Candidate,
) -> i32 {
    scan_group_with_mode(
        outside,
        neighbors,
        automorphisms,
        depth,
        neighbor_count,
        map_count,
        counts,
        progress,
        candidate,
        true,
    )
}

unsafe fn scan_group_with_mode(
    outside: *const u8,
    neighbors: *const u8,
    automorphisms: *const u8,
    depth: usize,
    neighbor_count: usize,
    map_count: usize,
    counts: *mut [u64; 4],
    progress: Progress,
    candidate: Candidate,
    root_p: bool,
) -> i32 {
    if !(5..=10).contains(&depth)
        || (root_p && depth != 5)
        || outside.is_null()
        || neighbors.is_null()
        || automorphisms.is_null()
        || counts.is_null()
    {
        return -1;
    }
    let outside_size = WIDTH - 1 - depth;
    let outside = std::slice::from_raw_parts(outside, outside_size);
    let group = Group {
        outside,
        neighbors: std::slice::from_raw_parts(neighbors, neighbor_count),
        automorphisms: std::slice::from_raw_parts(automorphisms, map_count << outside_size),
        peak: depth,
        root_p,
        empty_full_symmetry: depth == 5
            && map_count == 40_319
            && outside.iter().all(|&row| row == 0),
        progress,
        candidate,
    };
    let counts = &mut *counts;
    counts.fill(0);
    if group.visit(&mut [0; WIDTH], 0, 0, counts) {
        0
    } else {
        -1
    }
}
