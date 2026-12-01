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
fn cap_choices(h: i16) -> Vec<i16> {
    (0..=8)
        .rev()
        .filter(|&c| {
            let b = c + h;
            (6..=11).contains(&b)
                && b + c <= 17
                && (b != 11 || (2..=4).contains(&c))
                && (b != 10 || c <= 6)
        })
        .collect()
}
fn grouped_supports(graph: &[u16; 14], c: &[i16; 14]) -> Vec<u16> {
    let mut groups = vec![vec![0]];
    for v in 1..10 {
        if let Some(group) = groups
            .iter_mut()
            .skip(1)
            .find(|g| graph[g[0]] == graph[v] && c[g[0]] == c[v])
        {
            group.push(v);
        } else {
            groups.push(vec![v]);
        }
    }
    for v in 10..14 {
        groups.push(vec![v]);
    }
    fn visit(graph: &[u16; 14], groups: &[Vec<usize>], selected: u16, result: &mut Vec<u16>) {
        if groups.is_empty() {
            result.push(selected);
            return;
        }
        let group = &groups[0];
        visit(graph, &groups[1..], selected, result);
        if graph[group[0]] & selected != 0 {
            return;
        }
        let mut plus = selected;
        for &v in group {
            plus |= bit(v);
            visit(graph, &groups[1..], plus, result);
        }
    }
    let mut result = Vec::new();
    visit(graph, &groups, 0, &mut result);
    result
}
#[derive(Debug, Default)]
struct Stats {
    profiles: usize,
    cuts: usize,
    completions: usize,
    pretyped: usize,
    typed: usize,
    intrinsic: usize,
    probes: usize,
    coverage: usize,
}
#[derive(Clone, Copy)]
struct Profile {
    deficit: i16,
    loss: i16,
    high: i16,
}
struct Census {
    adj: [u16; 14],
    c: [i16; 14],
    h: [i16; 14],
    chosen: [usize; 9],
    rows: [u16; 9],
    permutations: Vec<[u16; 16]>,
    profiles: Vec<Profile>,
    domains: [Vec<i16>; 14],
    stats: Stats,
    minimum: i16,
}
impl Census {
    fn new() -> Self {
        let mut adj = [0; 14];
        adj[0] = 1022;
        let mut c = [0; 14];
        c[0] = 2;
        let mut h = [0; 14];
        h[0] = 9;
        let domains = std::array::from_fn(|d| cap_choices(d as i16));
        let mut profiles = vec![];
        for deficit in 1..=8 {
            for loss in 1..=33 {
                let high = 2 + 2 * deficit - loss;
                let b = 8 - deficit + high;
                if (1..=5).contains(&high) && (6..=10).contains(&b) && b + 8 - deficit <= 16 {
                    profiles.push(Profile {
                        deficit,
                        loss,
                        high,
                    });
                }
            }
        }
        let permutations = (0u16..256)
            .filter_map(|packed| {
                let p = [
                    (packed & 3) as usize,
                    ((packed >> 2) & 3) as usize,
                    ((packed >> 4) & 3) as usize,
                    (packed >> 6) as usize,
                ];
                if p.iter().fold(0, |mask, &j| mask | bit(j)) != 15 {
                    return None;
                }
                Some(std::array::from_fn(|m| {
                    bits(m as u16).fold(0, |mask, j| mask | bit(p[j]))
                }))
            })
            .collect();
        Self {
            adj,
            c,
            h,
            chosen: [0; 9],
            rows: [0; 9],
            permutations,
            profiles,
            domains,
            stats: Stats::default(),
            minimum: 99,
        }
    }
    fn types(&mut self, depth: usize, first: usize, deficit: i16, loss: i16) {
        if depth == 9 {
            let mut suffix = [0; 10];
            for i in (0..9).rev() {
                suffix[i] = suffix[i + 1] + self.h[i + 1] - 1;
            }
            if (8 - suffix[0]).max(0) > 16 - deficit || loss > 17 + deficit {
                return;
            }
            self.stats.profiles += 1;
            if self.stats.profiles % 1000 == 0 {
                eprintln!("{:?}", self.stats);
            }
            self.cut(0, &suffix, &mut [0; 4], 16 - deficit, 17 + deficit - loss);
            return;
        }
        for p in first..self.profiles.len() {
            let Profile {
                deficit: d,
                loss: l,
                high,
            } = self.profiles[p];
            if deficit + d > 16 || loss + l > 33 {
                continue;
            }
            self.c[depth + 1] = 8 - d;
            self.h[depth + 1] = high;
            self.chosen[depth] = p;
            self.types(depth + 1, p, deficit + d, loss + l);
        }
    }
    fn cut(
        &mut self,
        depth: usize,
        suffix: &[i16; 10],
        cols: &mut [i16; 4],
        shortage: i16,
        excess: i16,
    ) {
        if cols.iter().map(|v| (2 - v).max(0)).sum::<i16>() > shortage + suffix[depth]
            || cols.iter().map(|v| (v - 2).max(0)).sum::<i16>() > excess
        {
            return;
        }
        if depth == 9 {
            if !self.canonical_cut() {
                return;
            }
            self.stats.cuts += 1;
            let mut options = vec![];
            for u in 10..14 {
                for v in u + 1..14 {
                    if self.adj[u] & self.adj[v] == 0 {
                        options.push((u, v));
                    }
                }
            }
            self.complete(&options, 0);
            return;
        }
        let v = depth + 1;
        let start = if depth > 0 && self.chosen[depth] == self.chosen[depth - 1] {
            self.rows[depth - 1]
        } else {
            0
        };
        for m in start..16 {
            if count(m) != self.h[v] - 1 {
                continue;
            }
            if bits(m).any(|j| {
                cols[j] >= 2 + excess
                    || (0..j).any(|i| self.adj[10 + i] == self.adj[10 + j] && m & bit(i) == 0)
            }) {
                continue;
            }
            self.rows[depth] = m;
            self.adj[v] = 1 | (m << 10);
            for j in bits(m) {
                cols[j] += 1;
                self.adj[10 + j] |= bit(v);
            }
            self.cut(depth + 1, suffix, cols, shortage, excess);
            for j in bits(m) {
                cols[j] -= 1;
                self.adj[10 + j] ^= bit(v);
            }
        }
    }
    fn canonical_cut(&self) -> bool {
        for permutation in &self.permutations {
            let mut normalized = self.rows.map(|row| permutation[row as usize]);
            let mut start = 0;
            while start < normalized.len() {
                let mut end = start + 1;
                while end < normalized.len() && self.chosen[end] == self.chosen[start] {
                    end += 1;
                }
                normalized[start..end].sort_unstable();
                start = end;
            }
            if normalized < self.rows {
                return false;
            }
        }
        true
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
    fn optimistic_reaches(&self, mark: usize, pure_cost: &[i16; 14]) -> bool {
        let b = self.c[mark] + self.h[mark];
        for offset in 0u16..16 {
            let w = offset << 10;
            if bits(w).any(|v| self.adj[v] & w != 0) {
                continue;
            }
            let touch = count(self.adj[mark] & w);
            let mut old_counts = [0i16; 14];
            for v in 1..14 {
                old_counts[v] = count(self.adj[v] & w);
            }
            for have_p in [true, false] {
                let cross = touch + i16::from(have_p);
                let lost = self.h[mark] - cross;
                let first = (9).max(b + lost);
                if first > 13 {
                    continue;
                }
                let mut b0 = bits(w).map(|v| self.c[v] + self.h[v]).sum::<i16>();
                let mut d0 = bits(w).map(|v| 8 - self.c[v]).sum::<i16>();
                let mut ordinary = bits(w).map(|v| pure_cost[v]).sum::<i16>();
                if have_p {
                    b0 += 11;
                    d0 += 6;
                    ordinary += pure_cost[0];
                }
                let wcount = count(w) + i16::from(have_p);
                let mut old_hist_b = [0; 11];
                let mut old_hist_d = [0; 9];
                let mut old_hist_o = [0; 9];
                let (mut extra, mut short) = (0, 0);
                let mut base_w_short = 0;
                let mut max_w_send = [0; 10];
                let mut possible_old = 0;
                for v in 1..14 {
                    if v == mark || w & bit(v) != 0 {
                        continue;
                    }
                    let hv = old_counts[v] + i16::from(have_p && v < 10);
                    extra += (hv - 2).max(0);
                    if v < 10 {
                        short += (2 - hv).max(0);
                        if !have_p && hv == 0 {
                            old_hist_b[(self.c[v] + self.h[v]) as usize] += 1;
                            old_hist_d[(8 - self.c[v]) as usize] += 1;
                            old_hist_o[pure_cost[v] as usize] += 1;
                            max_w_send[possible_old] = self.h[v] - 1;
                            possible_old += 1;
                        }
                    } else {
                        base_w_short += (2 - hv).max(0);
                    }
                }
                max_w_send[..possible_old].sort_unstable_by(|a, b| b.cmp(a));
                let mut bq = Vec::with_capacity(9);
                let mut dq = Vec::with_capacity(9);
                let mut oq = Vec::with_capacity(9);
                for i in (0..old_hist_b.len()).rev() {
                    for _ in 0..old_hist_b[i] {
                        bq.push(i as i16);
                    }
                }
                for i in 0..old_hist_d.len() {
                    for _ in 0..old_hist_d[i] {
                        dq.push(i as i16);
                    }
                }
                for i in 0..old_hist_o.len() {
                    for _ in 0..old_hist_o[i] {
                        oq.push(i as i16);
                    }
                }
                let (mut bare, mut delta, mut cost, mut sending) = (b0, d0, ordinary, 0);
                for q in 0..=possible_old {
                    if q > 0 {
                        bare += bq[q - 1];
                        delta += dq[q - 1];
                        cost += oq[q - 1];
                        sending += max_w_send[q - 1];
                    }
                    let q = q as i16;
                    let t = wcount + q;
                    let h_extra = extra + if have_p { 0 } else { (q - 2).max(0) };
                    let h_short = short - 2 * q
                        + (base_w_short - sending).max(0)
                        + if have_p { 0 } else { (2 - q).max(0) };
                    for n in first.max(t)..=13 {
                        let moves = n - b;
                        if t > self.h[mark] + 2 * moves - lost {
                            continue;
                        }
                        let r = (self.c[mark] - moves + lost).max(0);
                        if t + r > n {
                            continue;
                        }
                        let e = h_extra + (cross + r - 2).max(0);
                        if bare + 5 * (n - t) - e < FLOOR[n as usize] {
                            continue;
                        }
                        if cost + e > 17 * n - 134 {
                            continue;
                        }
                        if delta + h_short > 5 * n + 28 + t - r - FLOOR[n as usize] {
                            continue;
                        }
                        return true;
                    }
                }
            }
        }
        false
    }
    fn completed(&mut self) {
        self.stats.completions += 1;
        for v in 10..14 {
            self.h[v] = count(self.adj[v]);
            let caps = &self.domains[self.h[v] as usize];
            if caps.is_empty() {
                return;
            }
            self.c[v] = caps[0];
        }
        let independent_w = (10..14).all(|u| (u + 1..14).all(|v| self.adj[u] & self.adj[v] != 0));
        if independent_w {
            for v in 10..14 {
                let Some(&upper) = self.domains[self.h[v] as usize]
                    .iter()
                    .find(|&&c| !matches!((self.h[v] + c, c), (11, 5) | (11, 6) | (10, 7)))
                else {
                    return;
                };
                self.c[v] = upper;
            }
        }
        let pure_cost: [i16; 14] = std::array::from_fn(|i| {
            let b = self.c[i] + self.h[i];
            if i == 0 || i < 10 && (b == 10 || b == 9 && self.c[i] == 7) {
                14 - b
            } else {
                0
            }
        });
        let root_cost = (1..10).map(|v| pure_cost[v]).sum::<i16>();
        let root_excess = 9
            + (10..14)
                .map(|v| (count(self.adj[v] & 1022) - 2).max(0))
                .sum::<i16>();
        if root_cost + root_excess > 53 {
            return;
        }
        for v in 1..10 {
            if self.h[v] + self.c[v] != 10 {
                continue;
            }
            let q = self.adj[v] & 15360;
            if bits(q).any(|u| self.adj[u] & q != 0) {
                return;
            }
            let (target, cap) = if self.c[v] == 6 { (30, 7) } else { (35, 9) };
            if bits(q).map(|i| self.h[i] + self.c[i]).sum::<i16>() < target
                || bits(q).map(|i| 8 - self.c[i]).sum::<i16>() > cap
            {
                return;
            }
        }
        let mut marks: Vec<usize> = (1..10).collect();
        marks.sort_unstable_by_key(|&m| -(self.c[m] + self.h[m]));
        for &mark in &marks {
            let b = self.h[mark] + self.c[mark];
            if !(7..10).contains(&b) {
                continue;
            }
            if (mark + 1..10)
                .any(|later| self.adj[later] == self.adj[mark] && self.c[later] == self.c[mark])
            {
                continue;
            }
            if !self.optimistic_reaches(mark, &pure_cost) {
                return;
            }
        }
        let possible = grouped_supports(&self.adj, &self.c);
        let maximum: [i16; 16] =
            std::array::from_fn(|m| bits((m as u16) << 10).map(|v| self.c[v]).sum());
        let mut tables = vec![];
        for mark in marks {
            if (mark + 1..10)
                .any(|later| self.adj[later] == self.adj[mark] && self.c[later] == self.c[mark])
            {
                continue;
            }
            let b = self.h[mark] + self.c[mark];
            if !(7..10).contains(&b) {
                continue;
            }
            let mut min = [120; 16];
            for &set in &possible {
                if set & bit(mark) != 0 {
                    continue;
                }
                let outside = (set >> 10) as usize;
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
                    if v < 10 {
                        static_c += self.c[v];
                    }
                }
                let ord = bits(set).map(|v| pure_cost[v]).sum::<i16>();
                let mut extra = 0;
                let mut short = 0;
                for v in bits(ALL ^ set ^ bit(mark)) {
                    let hh = count(self.adj[v] & set);
                    extra += (hh - 2).max(0);
                    short += (2 - hh).max(0);
                }
                for n in lo.max(t)..=13 {
                    let moves = n - b;
                    if t > self.h[mark] + 2 * moves - lost {
                        continue;
                    }
                    let r = (self.c[mark] - moves + lost).max(0);
                    if t + r > n {
                        continue;
                    }
                    let f = FLOOR[n as usize];
                    if ord + extra + (cross + r - 2).max(0) > 17 * n - 134 {
                        continue;
                    }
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
            let group: Vec<(u16, i16)> = min
                .iter()
                .enumerate()
                .filter_map(|(m, &v)| (v <= maximum[m]).then_some(((m as u16) << 10, v)))
                .collect();
            if group.is_empty() {
                return;
            }
            tables.push(group);
        }
        self.stats.pretyped += 1;
        self.assign(10, &possible, &tables, independent_w, &pure_cost);
    }
    fn assign(
        &mut self,
        v: usize,
        possible: &[u16],
        tables: &[Vec<(u16, i16)>],
        independent_w: bool,
        pure_cost: &[i16; 14],
    ) {
        if !tables.iter().all(|line| {
            line.iter()
                .any(|&(m, required)| bits(m).map(|j| self.c[j]).sum::<i16>() >= required)
        }) {
            return;
        }
        if v == 14 {
            self.terminal_probes(possible, pure_cost);
            return;
        }
        let upper = self.c[v];
        let caps = self.domains[self.h[v] as usize].clone();
        for c in caps {
            if independent_w && matches!((self.h[v] + c, c), (11, 5) | (11, 6) | (10, 7)) {
                continue;
            }
            self.c[v] = c;
            self.assign(v + 1, possible, tables, independent_w, pure_cost);
        }
        self.c[v] = upper;
    }
    fn terminal_probes(&mut self, possible: &[u16], pure_cost: &[i16; 14]) {
        for v in 1..10 {
            if self.h[v] + self.c[v] != 10 {
                continue;
            }
            let q = self.adj[v] & 15360;
            let (target, cap) = if self.c[v] == 6 { (30, 7) } else { (35, 9) };
            if bits(q).map(|i| self.h[i] + self.c[i]).sum::<i16>() < target
                || bits(q).map(|i| 8 - self.c[i]).sum::<i16>() > cap
            {
                return;
            }
        }
        self.stats.typed += 1;
        let b: [i16; 14] = std::array::from_fn(|v| self.c[v] + self.h[v]);
        let intrinsic: [i16; 14] = std::array::from_fn(|v| {
            if b[v] == 10 && self.c[v] == 8 {
                2
            } else if b[v] == 11 && self.c[v] == 7 {
                4
            } else {
                0
            }
        });
        let needed = |f: &[i16; 14]| -> i16 {
            (1..14)
                .map(|v| (f[v] - if v < 10 { 3 } else { 0 }).max(0))
                .sum()
        };
        if needed(&intrinsic) > 16 {
            self.stats.intrinsic += 1;
            return;
        }
        let mut exclusive = [0; 14];
        for mark in (1..14).rev() {
            if b[mark] < 7 {
                continue;
            }
            if mark < 10 {
                if let Some(later) = (mark + 1..10)
                    .find(|&v| self.adj[v] == self.adj[mark] && self.c[v] == self.c[mark])
                {
                    exclusive[mark] = exclusive[later];
                    continue;
                }
            }
            let mut best = 99;
            for &set in possible {
                if set & bit(mark) != 0 {
                    continue;
                }
                let cross = count(self.adj[mark] & set);
                let lost = self.h[mark] - cross;
                let t = count(set);
                let mut raw = 0;
                let mut delta = 0;
                for v in bits(set) {
                    raw += b[v];
                    delta += 8 - self.c[v];
                }
                let ord = bits(set).map(|v| pure_cost[v]).sum::<i16>();
                let mut short = 0;
                let mut extra = 0;
                for v in bits(ALL ^ set ^ bit(mark)) {
                    let k = count(self.adj[v] & set);
                    extra += (k - 2).max(0);
                    short += (2 - k).max(0);
                }
                for n in (b[mark] + lost).max(t).max(9)..=if mark < 10 && b[mark] == 10 {
                    10
                } else {
                    13
                } {
                    let moves = n - b[mark];
                    if t > self.h[mark] + 2 * moves - lost {
                        continue;
                    }
                    let r = (self.c[mark] - moves + lost).max(0);
                    if t + r > n {
                        continue;
                    }
                    let f = FLOOR[n as usize];
                    if ord + extra + (cross + r - 2).max(0) > 17 * n - 134 {
                        continue;
                    }
                    if raw + 5 * (n - t) - extra - (r + cross - 2).max(0) < f {
                        continue;
                    }
                    let budget = 5 * n + 28 + t - r - delta - f;
                    if short > budget {
                        continue;
                    }
                    best = best.min((r - budget).max(0));
                }
                if best == intrinsic[mark] {
                    break;
                }
            }
            if best == 99 {
                return;
            }
            exclusive[mark] = best;
        }
        self.stats.probes += 1;
        let demand = needed(&exclusive);
        self.minimum = self.minimum.min(demand);
        if demand <= 16 {
            self.stats.coverage += 1;
            println!(
                "survivor adj {:?} c {:?} exclusive {:?}",
                self.adj, self.c, exclusive
            );
        }
    }
}
fn main() {
    let mut census = Census::new();
    census.types(0, 0, 0, 0);
    println!("{:?}, minimum {}", census.stats, census.minimum);
    assert_eq!(census.stats.coverage, 119);
}
