const ALL: u16 = (1 << 14) - 1;
const FLOOR: [i16; 14] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 63, 74, 84, 95];
fn bits(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}
fn bit(i: usize) -> u16 {
    1 << i
}
fn count(mask: u16) -> i16 {
    mask.count_ones() as i16
}
fn cap_choices(h: i16, scope: Scope) -> Vec<i16> {
    (0..=8)
        .rev()
        .filter(|&c| {
            let b = c + h;
            let envelope = if scope == Scope::FourSpokeNoLeaf {
                16
            } else {
                17
            };
            let eleven_spokes = if scope.four_spoke() { 3..=4 } else { 1..=5 };
            (6..=11).contains(&b)
                && b + c <= envelope
                && (b != 11 || eleven_spokes.contains(&c))
                && (!scope.four_spoke() || b != 10 || c <= 6)
        })
        .collect()
}
fn supports(graph: &[u16; 14], remain: u16, set: u16, f: &mut impl FnMut(u16)) {
    if remain == 0 {
        f(set);
        return;
    }
    let v = remain.trailing_zeros() as usize;
    let remain = remain ^ bit(v);
    supports(graph, remain, set, f);
    supports(graph, remain & !graph[v], set | bit(v), f);
}
#[derive(Debug, Default)]
struct Stats {
    profiles: usize,
    cuts: usize,
    completions: usize,
    pretyped: usize,
    optional_upper: u64,
    early_cuts: usize,
    early_optional_upper: u64,
}
#[derive(Clone, Copy)]
struct Profile {
    deficit: i16,
    loss: i16,
    high: i16,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    AdjacentEleven,
    WithTenSeven,
    WithoutTenSeven,
    FourSpokeOldLeaf,
    FourSpokeNoLeaf,
}
impl Scope {
    fn four_spoke(self) -> bool {
        matches!(self, Self::FourSpokeOldLeaf | Self::FourSpokeNoLeaf)
    }
}

struct Census {
    scope: Scope,
    dump: bool,
    adj: [u16; 14],
    c: [i16; 14],
    h: [i16; 14],
    chosen: [usize; 14],
    rows: [u16; 14],
    spokes: i16,
    selected: usize,
    profiles: Vec<Profile>,
    domains: [Vec<i16>; 14],
    stats: Stats,
}
impl Census {
    fn new(scope: Scope, dump: bool) -> Self {
        let spokes = if scope.four_spoke() { 4 } else { 5 };
        let selected = (11 - spokes) as usize;
        let mut adj = [0; 14];
        adj[0] = (1 << (selected + 1)) - 2;
        let mut c = [0; 14];
        c[0] = spokes;
        let mut h = [0; 14];
        h[0] = selected as i16;
        let domains = std::array::from_fn(|d| cap_choices(d as i16, scope));
        let mut profiles = vec![];
        for deficit in 0..=8 {
            for loss in 0..=36 - 6 * spokes {
                let high = 1 + 2 * deficit - loss;
                let b = 8 - deficit + high;
                if (1..=spokes + 3).contains(&high)
                    && (6..=11).contains(&b)
                    && (b < 11
                        || (scope == Scope::AdjacentEleven
                            && (1..=5).contains(&(8 - deficit))
                            && 8 - deficit + spokes >= 8))
                    && (!(scope == Scope::WithoutTenSeven || scope.four_spoke())
                        || (b, 8 - deficit) != (10, 7))
                    && (scope != Scope::FourSpokeNoLeaf || b + (8 - deficit) <= 16)
                {
                    profiles.push(Profile {
                        deficit,
                        loss,
                        high,
                    });
                }
            }
        }
        Self {
            scope,
            dump,
            adj,
            c,
            h,
            chosen: [0; 14],
            rows: [0; 14],
            spokes,
            selected,
            profiles,
            domains,
            stats: Stats::default(),
        }
    }
    fn types(&mut self, depth: usize, first: usize, deficit: i16, loss: i16) {
        let max_deficit = 20 - 2 * self.spokes;
        let max_loss = 16 - 4 * self.spokes;
        let w = 13 - self.selected;
        if depth == self.selected {
            let has_eleven = (1..=self.selected).any(|v| self.h[v] + self.c[v] == 11);
            let has_ten_seven =
                (1..=self.selected).any(|v| (self.h[v] + self.c[v], self.c[v]) == (10, 7));
            if (self.scope == Scope::AdjacentEleven && !has_eleven)
                || (self.scope == Scope::WithTenSeven && !has_ten_seven)
            {
                return;
            }
            if self.scope == Scope::FourSpokeOldLeaf
                && (1..=self.selected)
                    .filter(|&v| (self.h[v] + self.c[v], self.c[v]) == (9, 8))
                    .count()
                    != 1
            {
                return;
            }
            let mut suffix = [0; 14];
            for i in (0..self.selected).rev() {
                suffix[i] = suffix[i + 1] + self.h[i + 1] - 1;
            }
            if (2 * w as i16 - suffix[0]).max(0) > max_deficit - deficit
                || loss > max_loss + deficit
            {
                return;
            }
            self.stats.profiles += 1;
            self.cut(
                0,
                &suffix,
                &mut [0; 7][..w],
                max_deficit - deficit,
                max_loss + deficit - loss,
            );
            return;
        }
        for p in first..self.profiles.len() {
            let Profile {
                deficit: d,
                loss: l,
                high,
            } = self.profiles[p];
            if deficit + d > max_deficit || loss + l > max_loss + max_deficit {
                continue;
            }
            self.c[depth + 1] = 8 - d;
            self.h[depth + 1] = high;
            self.chosen[depth] = p;
            self.types(depth + 1, p, deficit + d, loss + l);
        }
    }
    fn cut(&mut self, depth: usize, suffix: &[i16], cols: &mut [i16], shortage: i16, excess: i16) {
        if cols.iter().map(|v| (2 - v).max(0)).sum::<i16>() > shortage + suffix[depth]
            || cols.iter().map(|v| (v - 2).max(0)).sum::<i16>() > excess
        {
            return;
        }
        let first_omission = self.selected + 1;
        if depth == self.selected {
            self.stats.cuts += 1;
            let mut optional = vec![];
            for u in first_omission..14 {
                for v in u + 1..14 {
                    if self.adj[u] & self.adj[v] == 0 {
                        optional.push((u, v));
                    }
                }
            }
            self.stats.optional_upper += 1u64 << optional.len();
            if !self.possible_old_probes(&optional) {
                return;
            }
            self.stats.early_cuts += 1;
            self.stats.early_optional_upper += 1u64 << optional.len();
            self.complete(&optional, 0);
            return;
        }
        let v = depth + 1;
        let start = if depth > 0 && self.chosen[depth] == self.chosen[depth - 1] {
            self.rows[depth - 1]
        } else {
            0
        };
        for m in start..(1 << cols.len()) {
            if count(m) != self.h[v] - 1 {
                continue;
            }
            if bits(m).any(|j| {
                cols[j] >= 2 + excess
                    || (0..j).any(|i| {
                        self.adj[first_omission + i] == self.adj[first_omission + j]
                            && m & bit(i) == 0
                    })
            }) {
                continue;
            }
            self.rows[depth] = m;
            self.adj[v] = 1 | (m << first_omission);
            for j in bits(m) {
                cols[j] += 1;
                self.adj[first_omission + j] |= bit(v);
            }
            self.cut(depth + 1, suffix, cols, shortage, excess);
            for j in bits(m) {
                cols[j] -= 1;
                self.adj[first_omission + j] ^= bit(v);
            }
        }
    }
    fn required_four_sets(&self, possible: &[u16; 14]) -> bool {
        if self.scope == Scope::FourSpokeOldLeaf {
            return self.leaf_spoke_has_support(possible);
        }
        if self.scope != Scope::WithTenSeven {
            return true;
        }
        let first = self.selected + 1;
        let outside = ALL ^ ((1 << first) - 1);
        for x in 1..first {
            if (self.h[x] + self.c[x], self.c[x]) != (10, 7) {
                continue;
            }
            let old = self.adj[x] & outside;
            let available = outside ^ old;
            let mut found = false;
            for a in bits(available) {
                for b in bits(available & !((1 << (a + 1)) - 1)) {
                    let q = old | bit(a) | bit(b);
                    if bits(q).any(|w| self.adj[w] & q != 0) {
                        continue;
                    }
                    let mut limits = [(0, 0); 4];
                    for (i, w) in bits(q).enumerate() {
                        limits[i] = (count(self.adj[w]), count(possible[w] & !q));
                    }
                    let profiles = [[3, 3, 3, 3], [3, 3, 3, 4], [1, 3, 3, 6]];
                    if profiles.iter().any(|h| fits_degrees(h, &limits, 0, 0)) {
                        found = true;
                        break;
                    }
                }
                if found {
                    break;
                }
            }
            if !found {
                return false;
            }
        }
        true
    }
    fn leaf_spoke_has_support(&self, possible: &[u16; 14]) -> bool {
        let first = self.selected + 1;
        let outside = ALL ^ ((1 << first) - 1);
        let mut q = outside;
        while q != 0 {
            if count(q) == 4
                && bits(q).all(|v| self.adj[v] & q == 0)
                && bits(outside ^ q).any(|v| count(self.adj[v]) <= 7 && count(possible[v]) >= 7)
            {
                let mut limits = [(0, 0); 4];
                for (i, v) in bits(q).enumerate() {
                    limits[i] = (count(self.adj[v]), count(possible[v] & !q));
                }
                if fits_degrees(&[1, 1, 4, 4], &limits, 0, 0) {
                    return true;
                }
            }
            q = (q - 1) & outside;
        }
        false
    }
    fn possible_old_probes(&self, optional: &[(usize, usize)]) -> bool {
        let mut possible = self.adj;
        for &(u, v) in optional {
            possible[u] |= bit(v);
            possible[v] |= bit(u);
        }
        if !self.required_four_sets(&possible) {
            return false;
        }
        let mut bare = [0; 14];
        let mut low = [0; 14];
        let mut ordinary_cost = [0; 14];
        for v in 0..14 {
            if v <= self.selected {
                bare[v] = self.h[v] + self.c[v];
                low[v] = self.c[v];
                if bare[v] == 11 || (bare[v], low[v]) == (10, 7) {
                    ordinary_cost[v] = 14 - bare[v];
                }
            } else {
                let h_min = count(self.adj[v]);
                let h_max = count(possible[v]);
                for h in h_min..=h_max {
                    for &c in &self.domains[h as usize] {
                        bare[v] = bare[v].max(h + c);
                        low[v] = low[v].max(c);
                    }
                }
                if bare[v] == 0 {
                    return false;
                }
            }
        }
        let mut pending = ((1 << (self.selected + 1)) - 2)
            & bits(ALL)
                .filter(|&v| bare[v] >= 7)
                .fold(0, |s, v| s | bit(v));
        supports(&self.adj, ALL, 0, &mut |support| {
            if pending == 0 {
                return;
            }
            let t = count(support);
            let mut high_sum = 0;
            let mut deficit = 0;
            let mut cost = 0;
            for v in bits(support) {
                high_sum += bare[v];
                deficit += 8 - low[v];
                cost += ordinary_cost[v];
            }
            let forced = std::array::from_fn::<_, 14, _>(|v| count(self.adj[v] & support));
            let potential = std::array::from_fn::<_, 14, _>(|v| count(possible[v] & support));
            let excess: i16 = bits(ALL ^ support).map(|v| (forced[v] - 2).max(0)).sum();
            let short: i16 = bits(ALL ^ support).map(|v| (2 - potential[v]).max(0)).sum();
            for v in bits(pending & !support) {
                let lost = self.h[v] - forced[v];
                let other_excess = excess - (forced[v] - 2).max(0);
                let other_short = short - (2 - potential[v]).max(0);
                for n in (bare[v] + lost).max(9).max(t)..=11 {
                    let steps = n - bare[v];
                    if t > self.h[v] + 2 * steps - lost {
                        continue;
                    }
                    let r = (low[v] - steps + lost).max(0);
                    if r + t > n {
                        continue;
                    }
                    let centered = (forced[v] + r - 2).max(0);
                    if high_sum + 5 * (n - t) - other_excess - centered < FLOOR[n as usize]
                        || deficit + other_short > 5 * n + 28 + t - r - FLOOR[n as usize]
                        || cost + other_excess + centered > 17 * n - 134
                    {
                        continue;
                    }
                    pending &= !bit(v);
                    break;
                }
            }
        });
        pending == 0
    }
    fn complete(&mut self, allowed: &[(usize, usize)], depth: usize) {
        if depth == allowed.len() {
            self.completed();
            return;
        }
        let (u, v) = allowed[depth];
        self.complete(allowed, depth + 1);
        if self.adj[u] & self.adj[v] != 0 {
            return;
        }
        self.adj[u] |= bit(v);
        self.adj[v] |= bit(u);
        self.complete(allowed, depth + 1);
        self.adj[u] ^= bit(v);
        self.adj[v] ^= bit(u);
    }
    fn completed(&mut self) {
        self.stats.completions += 1;
        if !self.required_four_sets(&self.adj) {
            return;
        }
        let first_omission = self.selected + 1;
        for v in first_omission..14 {
            self.h[v] = count(self.adj[v]);
            let caps = &self.domains[self.h[v] as usize];
            if caps.is_empty() {
                return;
            }
            self.c[v] = caps[0];
        }
        let mut possible = Vec::with_capacity(1000);
        supports(&self.adj, ALL, 0, &mut |set| possible.push(set));
        let omitted_sets = 1 << (13 - self.selected);
        let maximum: Vec<i16> = (0..omitted_sets)
            .map(|m| bits((m as u16) << first_omission).map(|v| self.c[v]).sum())
            .collect();
        for mark in 1..first_omission {
            let b = self.h[mark] + self.c[mark];
            if b < 7 {
                continue;
            }
            let mut min = [120; 128];
            for &set in &possible {
                if set & bit(mark) != 0 {
                    continue;
                }
                let outside = (set >> first_omission) as usize;
                if min[outside] <= 0 {
                    continue;
                }
                let cross = count(set & self.adj[mark]);
                let lost = self.h[mark] - cross;
                let t = count(set);
                let lo = (b + lost).max(9);
                if lo > 13 {
                    continue;
                }
                let mut required = 120;
                let mut raw_hi = 0;
                let mut static_c = 0;
                for v in bits(set) {
                    raw_hi += self.h[v];
                    if v < first_omission {
                        static_c += self.c[v];
                    }
                }
                let mut extra = 0;
                let mut short = 0;
                for v in bits(ALL ^ set ^ bit(mark)) {
                    let hh = count(self.adj[v] & set);
                    extra += (hh - 2).max(0);
                    short += (2 - hh).max(0);
                }
                for n in lo.max(t)..=11 {
                    let moves = n - b;
                    if t > self.h[mark] + 2 * moves - lost {
                        continue;
                    }
                    let r = (self.c[mark] - moves + lost).max(0);
                    if t + r > n {
                        continue;
                    }
                    let f = FLOOR[n as usize];
                    let cap = 5 * n + 28 + t - r - f - short;
                    let needed = (8 * t - cap)
                        .max(f + extra + (cross + r - 2).max(0) - 5 * (n - t) - raw_hi)
                        - static_c;
                    required = required.min(needed);
                }
                if required <= maximum[outside] {
                    min[outside] = min[outside].min(required);
                }
                if min[0] <= 0 {
                    break;
                }
            }
            if min[0] <= 0 {
                continue;
            }
            let group: Vec<(u16, i16)> = min[..omitted_sets]
                .iter()
                .enumerate()
                .filter_map(|(m, &v)| {
                    (v <= maximum[m]).then_some(((m as u16) << first_omission, v))
                })
                .collect();
            if group.is_empty() {
                return;
            }
        }
        self.stats.pretyped += 1;
        if self.dump {
            println!(
                "projection adj {:?} c {:?} h {:?}",
                self.adj, self.c, self.h
            );
        }
    }
}
fn fits_degrees(d: &[i16; 4], limits: &[(i16, i16); 4], depth: usize, used: u16) -> bool {
    if depth == 4 {
        return true;
    }
    let (low, high) = limits[depth];
    (0..4).any(|i| {
        used & bit(i) == 0
            && (low..=high).contains(&d[i])
            && fits_degrees(d, limits, depth + 1, used | bit(i))
    })
}
pub fn run(scope: Scope, dump: bool) -> [usize; 5] {
    let mut census = Census::new(scope, dump);
    census.types(0, 0, 0, 0);
    let stats = census.stats;
    println!("{stats:?}");
    [
        stats.profiles,
        stats.cuts,
        stats.early_cuts,
        stats.completions,
        stats.pretyped,
    ]
}
