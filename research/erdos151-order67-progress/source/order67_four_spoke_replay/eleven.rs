const FULL: u16 = (1 << 14) - 1;
const OLD: u16 = 254;
const W: u16 = FULL ^ (OLD | 1);
const FLOOR: [i16; 5] = [52, 63, 74, 84, 95];
const PROBE_ORDER: [usize; 14] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13];

#[derive(Clone, Copy)]
struct Root {
    chosen: u16,
    retained: i16,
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

#[derive(Clone, Copy)]
struct Pure { nine: u16, ten: u16, eleven: u16 }

impl Pure {
    fn cost(self, mask: u16) -> i16 {
        5 * (mask & self.nine).count_ones() as i16
            + 4 * (mask & self.ten).count_ones() as i16
            + 3 * (mask & self.eleven).count_ones() as i16
    }
}

fn pure_fixed(fixed: &[i16; 14], h: &[i16; 14]) -> Pure {
    let mut pure = Pure {nine: 0, ten: 0, eleven: 1};
    for v in 1..14 {
        match (h[v], fixed[v]) {
            (1, 8) => pure.nine |= 1 << v,
            (3, 7) => pure.ten |= 1 << v,
            (5, 6) => pure.eleven |= 1 << v,
            _ => (),
        }
    }
    pure
}

fn low_sum(rows: &[Row], c: &[i16; 14]) -> Vec<i16> {
    rows.iter().map(|row| indices(row.chosen).map(|v| c[v]).sum()).collect()
}

fn probe(v: usize, c: i16, h: i16, rows: &[Row], sums: &[i16], pure: Pure, root: Root, first: bool) -> Option<i16> {
    let b = c + h;
    if b < 7 { return Some(0); }
    let mut best = None;
    for (row, &sum) in rows.iter().zip(sums) {
        if row.chosen & (1 << v) != 0 || (v == 0 && row.chosen != root.chosen) { continue; }
        let seen = row.crossings[v] as i16;
        let lost = h - seen;
        let ordinary = pure.cost(row.chosen);
        let first_order = 9.max(b + lost).max(row.t);
        let outside_excess = row.excess - (seen - 2).max(0);
        let outside_shortage = row.shortage - (2 - seen).max(0);
        for n in first_order..=13 {
            if v == 0 && n != 11 { continue; }
            let moves = n - b;
            if row.t > h + 2 * moves - lost { continue; }
            let r = if v == 0 { root.retained } else { (c - moves + lost).max(0) };
            if row.t + r > n || (n == 13 && r >= 4) { continue; }
            let extra = outside_excess + (seen + r - 2).max(0);
            let ordinary_slack = 17 * n - 134 - ordinary - extra;
            let floor = FLOOR[(n - 9) as usize];
            let slack = ordinary_slack.min(sum + row.raw_high + 5 * (n - row.t) - extra - floor);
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
    profiles: u64,
    cuts: u64,
    graphs: u64,
    cheap: u64,
    optimistic: u64,
    labels: u64,
    typed: u64,
    incidence: u64,
    cover: u64,
}

fn propagate(domains: &mut [u16; 14], h: &[i16; 14], rows: &[Row], pure: Pure, root: Root) -> bool {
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
        let demand: i16 = (1..14).map(|v| (f[v] - 3 * ((root.chosen >> v) & 1) as i16).max(0)).sum();
        let capacity = 5 * (11 - root.chosen.count_ones() as i16) - root.retained + 8;
        if demand <= capacity {
            counts.cover += 1;
            println!("{{\"adjacency\":{adj:?},\"c\":{c:?},\"F\":{f:?},\"selected\":{},\"retained\":{},\"cover\":{demand}}}",
                root.chosen, root.retained);
        }
    }
}

fn cheap_old_probe(mark: usize, adj: &[u16; 14], h: &[i16; 14], c: &[i16; 14], pure: Pure) -> bool {
    let grade = h[mark] + c[mark];
    for local in 0..64u16 {
        let chosen_w = local << 8;
        if indices(chosen_w).any(|v| adj[v] & chosen_w != 0) { continue; }
        let mut have_b = 0;
        let mut have_d = 0;
        for v in indices(chosen_w) { have_b += h[v] + c[v]; have_d += 8 - c[v]; }
        let crossing = adj.map(|mask| (mask & chosen_w).count_ones() as i16);
        for with_p in [true, false] {
            let have_p = i16::from(with_p);
            let seen = crossing[mark] + have_p;
            let lost = h[mark] - seen;
            if grade + lost > 13 { continue; }
            let mut old_grade = [0i16; 7];
            let mut old_delta = [0i16; 7];
            let mut old_pure = [0i16; 7];
            let mut old_send = [0i16; 7];
            let mut available = 0;
            let mut off_excess = 0;
            let mut old_short = 0;
            let mut w_short = 0;
            for v in indices(OLD & !(1 << mark)) {
                let into = crossing[v] + have_p;
                off_excess += (into - 2).max(0);
                old_short += (2 - into).max(0);
                if into == 0 {
                    old_grade[available] = h[v] + c[v];
                    old_delta[available] = 8 - c[v];
                    old_pure[available] = pure.cost(1 << v);
                    old_send[available] = h[v] - 1;
                    available += 1;
                }
            }
            for v in indices(W & !chosen_w) {
                off_excess += (crossing[v] - 2).max(0);
                w_short += (2 - crossing[v]).max(0);
            }
            old_grade[..available].sort_unstable_by(|a,b| b.cmp(a));
            old_delta[..available].sort_unstable();
            old_pure[..available].sort_unstable();
            old_send[..available].sort_unstable_by(|a,b| b.cmp(a));
            let mut raw = have_b + 11 * have_p;
            let mut delta = have_d + 4 * have_p;
            let mut ordinary = pure.cost(chosen_w) + 3 * have_p;
            let mut send = 0;
            for j in 0..=available {
                if j != 0 {
                    raw += old_grade[j - 1]; delta += old_delta[j - 1];
                    ordinary += old_pure[j - 1]; send += old_send[j - 1];
                }
                let q = j as i16;
                let t = chosen_w.count_ones() as i16 + have_p + q;
                let hs = old_short - 2*q + (w_short-send).max(0) + if with_p {0} else {(2-q).max(0)};
                let he = off_excess + if with_p {0} else {(q-2).max(0)};
                for n in 9.max(grade + lost).max(t)..=13 {
                    let m = n - grade;
                    let r = (c[mark] - m + lost).max(0);
                    if t > h[mark] + 2*m - lost || t+r > n || n==13 && r>=4 { continue; }
                    let extra = he + (seen+r-2).max(0);
                    let floor = FLOOR[(n-9) as usize];
                    if raw + 5*(n-t) - extra >= floor && ordinary + extra <= 17*n-134
                        && delta + hs <= 5*n+28+t-r-floor { return true; }
                }
            }
        }
    }
    false
}

fn inspect(adj: [u16; 14], fixed: [i16; 14], old_t: bool, counts: &mut Counts) {
    counts.graphs += 1;
    if counts.graphs % 250_000 == 0 { eprintln!("{counts:?}"); }
    let h = adj.map(|a| a.count_ones() as i16);
    let mut domains = [0u16; 14];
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
    let upper = domains.map(|mask| 15 - mask.leading_zeros() as i16);
    let pure = pure_fixed(&fixed, &h);
    if old_t {
        let deficit: i16 = indices(W).map(|v| 8-upper[v]).sum();
        let grade: i16 = indices(W).map(|v| upper[v]+h[v]).sum();
        let zeros = indices(OLD).filter(|&v| h[v]==1).count() as i16;
        if deficit + zeros > 2 || grade < 54 { return; }
    }
    if pure.cost(OLD) + 9 + indices(W).map(|v| (h[v] - (adj[v] & W).count_ones() as i16 - 2).max(0)).sum::<i16>() > 53 {
        return;
    }
    for v in indices(OLD) {
        if fixed[v]+h[v] < 7 { continue; }
        if (1..v).any(|u| fixed[u]==fixed[v] && adj[u]==adj[v]) { continue; }
        if !cheap_old_probe(v, &adj, &h, &upper, pure) { return; }
    }
    counts.cheap += 1;
    let mut rows = Vec::with_capacity(1024);
    independent(FULL, 0, &adj, &h, &mut rows);
    let root = Root {chosen: OLD, retained: 4};
    if !propagate(&mut domains, &h, &rows, pure, root) { return; }
    counts.optimistic += 1;
    assign(domains, &adj, &h, &rows, root, counts);
}

#[derive(Clone, Copy)]
struct Type { low: i16, row_size: i16 }

struct Census {
    counts: Counts,
    adj: [u16; 14],
    fixed: [i16; 14],
    types: Vec<Type>,
    type_at: [usize; 7],
    row_at: [u16; 7],
    sizes: [i16; 7],
    column_permutations: Vec<[u16; 64]>,
    old_t: bool,
    only_count: bool,
}

impl Census {
    fn new(old_t: bool, only_count: bool) -> Self {
        let mut adj = [0; 14]; adj[0] = OLD;
        let mut fixed = [-1; 14]; fixed[0] = 4;
        let mut types = Vec::new();
        for c in 2..=7 {
            for k in 0..=6 {
                let b = c + k + 1;
                if (6..=11).contains(&b) && b+c <= 16 + i16::from(old_t)
                    && (b != 11 || (4..=5).contains(&c)) {
                    types.push(Type {low: c, row_size: k});
                }
            }
        }
        let permutations = (0u32..1<<18).filter_map(|i| {
            let columns: [usize; 6] = std::array::from_fn(|j| (i as usize >> (3*j)) & 7);
            if columns.iter().fold(0u16, |s,&v| s | (1 << v)) != 63 { return None; }
            Some(std::array::from_fn(|m| indices(m as u16).fold(0, |s, v| s | (1 << columns[v]))))
        }).collect();
        Self {counts: Counts::default(), adj, fixed, types, type_at:[0;7], row_at:[0;7], sizes:[0;7],
            column_permutations:permutations, old_t, only_count}
    }

    fn profile(&mut self, i: usize, first: usize, spent: i16, old_t_count: i16) {
        if i==7 {
            if self.old_t && old_t_count==0 { return; }
            let mut suffix = [0; 8];
            for j in (0..7).rev() { suffix[j] = suffix[j+1] + self.sizes[j]; }
            if suffix[0] < 7+spent { return; }
            self.counts.profiles += 1;
            self.cut(0, [0;6], &suffix, 7+spent);
            return;
        }
        for id in first..self.types.len() {
            let ty = self.types[id];
            let updated = spent + 7 - ty.low;
            if updated > (if self.old_t {1} else {5}) { continue; }
            self.fixed[1+i] = ty.low;
            self.type_at[i] = id;
            self.sizes[i] = ty.row_size;
            self.profile(i+1, id, updated, old_t_count + i16::from(ty.low==7 && ty.row_size==2));
        }
    }

    fn is_canonical(&self) -> bool {
        for p in &self.column_permutations {
            let mut image = self.row_at.map(|v| p[v as usize]);
            let mut first = 0;
            while first < 7 {
                let mut until = first + 1;
                while until < 7 && self.type_at[until] == self.type_at[first] { until += 1; }
                image[first..until].sort_unstable();
                first = until;
            }
            if image < self.row_at { return false; }
        }
        true
    }

    fn cut(&mut self, i: usize, columns: [i16;6], suffix: &[i16;8], target: i16) {
        let capped: i16 = columns.iter().map(|&v| v.min(2)).sum();
        if capped + suffix[i] < target { return; }
        if i==7 {
            if !self.is_canonical() { return; }
            self.counts.cuts += 1;
            if self.old_t {
                if self.only_count { self.counts.graphs += 1; }
                else { inspect(self.adj, self.fixed, true, &mut self.counts); }
                return;
            }
            let choices: Vec<_> = (8..14).flat_map(|u| (u+1..14).map(move |v| (u,v)))
                .filter(|&(u,v)| self.adj[u] & self.adj[v]==0).collect();
            self.finish(&choices);
            return;
        }
        let lower = if i>0 && self.type_at[i-1]==self.type_at[i] { self.row_at[i-1] } else { 0 };
        for m in lower..64u16 {
            if m.count_ones() as i16 != self.sizes[i] { continue; }
            if indices(m).any(|v| (0..v).any(|u| self.adj[8+u]==self.adj[8+v] && m & (1<<u)==0)) { continue; }
            self.row_at[i] = m;
            self.adj[1+i] = 1 | (m<<8);
            let mut next = columns;
            for v in indices(m) { self.adj[8+v] |= 1 << (1+i); next[v] += 1; }
            self.cut(i+1, next, suffix, target);
            for v in indices(m) { self.adj[8+v] ^= 1 << (1+i); }
        }
    }

    fn finish(&mut self, choices: &[(usize,usize)]) {
        let Some((&(u,v), rest)) = choices.split_first() else {
            if self.only_count { self.counts.graphs += 1; }
            else { inspect(self.adj, self.fixed, false, &mut self.counts); }
            return;
        };
        self.finish(rest);
        if self.adj[u] & self.adj[v] == 0 {
            self.adj[u] |= 1 << v; self.adj[v] |= 1 << u;
            self.finish(rest);
            self.adj[u] ^= 1 << v; self.adj[v] ^= 1 << u;
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert!(matches!(args.get(1).map(String::as_str), Some("old-t" | "no-old-t")));
    let mut census = Census::new(args[1]=="old-t", args.iter().any(|a| a=="--count"));
    census.profile(0, 0, 0, 0);
    println!("{:?}", census.counts);
}
