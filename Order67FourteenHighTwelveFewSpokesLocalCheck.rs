use std::env;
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
fn cap_choices(h: i16, spokes: i16) -> Vec<i16> {
    (0..=8)
        .rev()
        .filter(|&c| {
            let b = c + h;
            (6..=12).contains(&b) && b + c <= 18 && (b != 12 || c <= spokes)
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
    chosen: [usize; 14],
    rows: [u16; 14],
    spokes: i16,
    selected: usize,
    profiles: Vec<Profile>,
    domains: [Vec<i16>; 14],
    stats: Stats,
    minimum: i16,
}
impl Census {
    fn new(spokes: i16) -> Self {
        let selected = (12 - spokes) as usize;
        let mut adj = [0; 14];
        adj[0] = (1 << (selected + 1)) - 2;
        let mut c = [0; 14];
        c[0] = spokes;
        let mut h = [0; 14];
        h[0] = selected as i16;
        let domains = std::array::from_fn(|d| cap_choices(d as i16, spokes));
        let mut profiles = vec![];
        for deficit in 0..=8 {
            for loss in 1..=42 - 7 * spokes {
                let high = 2 + 2 * deficit - loss;
                let b = 8 - deficit + high;
                if (1..=spokes + 2).contains(&high) && (6..=11).contains(&b) {
                    profiles.push(Profile {
                        deficit,
                        loss,
                        high,
                    });
                }
            }
        }
        Self {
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
            minimum: 99,
        }
    }
    fn types(&mut self, depth: usize, first: usize, deficit: i16, loss: i16) {
        let max_deficit = 16 - 2 * self.spokes;
        let max_loss = 26 - 5 * self.spokes;
        let w = 13 - self.selected;
        if depth == self.selected {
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
                &mut [0; 4][..w],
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
        let mut tables = vec![];
        for mark in 1..first_omission {
            let b = self.h[mark] + self.c[mark];
            if b < 7 {
                continue;
            }
            let mut min = [120; 16];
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
            tables.push(group);
        }
        self.stats.pretyped += 1;
        self.assign(first_omission, &possible, &tables);
    }
    fn assign(&mut self, v: usize, possible: &[u16], tables: &[Vec<(u16, i16)>]) {
        if !tables.iter().all(|line| {
            line.iter()
                .any(|&(m, required)| bits(m).map(|j| self.c[j]).sum::<i16>() >= required)
        }) {
            return;
        }
        if v == 14 {
            self.terminal_probes(possible);
            return;
        }
        let caps = self.domains[self.h[v] as usize].clone();
        for &c in &caps {
            self.c[v] = c;
            self.assign(v + 1, possible, tables);
        }
        self.c[v] = caps[0];
    }
    fn terminal_probes(&mut self, possible: &[u16]) {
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
        let capacity = 4 * self.spokes + 3;
        let needed = |f: &[i16; 14]| -> i16 {
            (1..14)
                .map(|v| (f[v] - if v <= self.selected { 2 } else { 0 }).max(0))
                .sum()
        };
        if needed(&intrinsic) > capacity {
            self.stats.intrinsic += 1;
            return;
        }
        let mut exclusive = [0; 14];
        for mark in 1..14 {
            if b[mark] < 7 {
                continue;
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
                let mut short = 0;
                let mut extra = 0;
                for v in bits(ALL ^ set ^ bit(mark)) {
                    let k = count(self.adj[v] & set);
                    extra += (k - 2).max(0);
                    short += (2 - k).max(0);
                }
                for n in (b[mark] + lost).max(t).max(9)..=13 {
                    let moves = n - b[mark];
                    if t > self.h[mark] + 2 * moves - lost {
                        continue;
                    }
                    let r = (self.c[mark] - moves + lost).max(0);
                    if t + r > n {
                        continue;
                    }
                    let f = FLOOR[n as usize];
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
        if demand <= capacity {
            self.stats.coverage += 1;
            assert_eq!(self.spokes, 2);
            assert_eq!(
                self.adj,
                [
                    2046, 2049, 2049, 2049, 2049, 2049, 2049, 2049, 2049, 12289, 12289, 12798,
                    3584, 3584
                ]
            );
            assert_eq!(self.c, [2, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 2, 6, 6]);
            println!(
                "survivor adj {:?} c {:?} exclusive {:?}",
                self.adj, self.c, exclusive
            );
        }
    }
}
fn main() {
    let spokes = env::args()
        .nth(1)
        .expect("Pass the marked low degree: 1, 2 or 3")
        .parse()
        .expect("The marked low degree is an integer");
    assert!((1..=3).contains(&spokes));
    let mut census = Census::new(spokes);
    census.types(0, 0, 0, 0);
    println!("{:?}, minimum {}", census.stats, census.minimum);
    let s = census.stats;
    let counts = [
        s.profiles,
        s.cuts,
        s.completions,
        s.pretyped,
        s.typed,
        s.intrinsic,
        s.probes,
        s.coverage,
    ];
    match spokes {
        1 => {
            assert_eq!(counts, [30394, 106951, 123422, 926, 1019, 320, 41, 0]);
            assert_eq!(census.minimum, 29);
        }
        2 => {
            assert_eq!(counts, [23830, 570042, 969708, 8213, 82620, 748, 41, 1]);
            assert_eq!(census.minimum, 10);
        }
        3 => assert_eq!(counts, [9370, 662591, 2792043, 32504, 236110, 340, 0, 0]),
        _ => unreachable!(),
    }
}
