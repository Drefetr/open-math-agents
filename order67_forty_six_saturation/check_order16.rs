use std::env;
use std::fs;
use std::time::Instant;

fn decode(line: &str) -> Vec<u16> {
    let b = line.as_bytes();
    let n = (b[0] - 63) as usize;
    let mut g = vec![0u16; n];
    let mut pos = 0usize;
    let mut idx = 1usize;
    for i in 0..n {
        for j in 0..i {
            let bit = (b[idx + pos / 6] - 63) >> (5 - (pos % 6)) & 1;
            if bit != 0 {
                g[i] |= 1u16 << j;
                g[j] |= 1u16 << i;
            }
            pos += 1;
        }
    }
    g
}

struct Solver {
    n: usize,
    full: u32,
    adj: Vec<u32>,
    alpha: Vec<u8>,
    cand: Vec<(u16, Vec<usize>)>,
    cap: Vec<i32>,
    h: usize,
    r: usize,
    count: usize,
    cap_count: usize,
}

impl Solver {
    fn new(g: &[u16], h: usize, r: usize, cap_count: usize) -> Self {
        let n = g.len();
        let full = (1u32 << n) - 1;
        let adj: Vec<u32> = g.iter().map(|&x| x as u32).collect();
        let mut alpha = vec![0u8; 1 << n];
        for s in 1..(1u32 << n) {
            let v = s.trailing_zeros() as usize;
            let rest = s & !(1u32 << v);
            let a = alpha[rest as usize];
            let b = 1 + alpha[(rest & !adj[v]) as usize];
            alpha[s as usize] = a.max(b);
        }
        let lower = if n + r >= 18 { (n + r - 18) as i32 } else { 0 };
        let mut sets: Vec<Vec<u16>> = vec![Vec::new(); h + 2];
        for m in 0..(1u32 << n) {
            let pc = m.count_ones() as usize;
            if pc <= h + 1 && alpha[m as usize] as usize == pc {
                sets[pc].push(m as u16);
            }
        }
        let mut cand = Vec::new();
        for k in lower as usize..=h {
            for &m in &sets[k] {
                let mut verts = Vec::new();
                let mut x = m as u32;
                while x != 0 {
                    let v = x.trailing_zeros() as usize;
                    verts.push(v);
                    x &= x - 1;
                }
                cand.push((m, verts));
            }
        }
        let cap = (0..n).map(|i| (h as i32 + 1) - adj[i].count_ones() as i32).collect();
        Solver { n, full, adj, alpha, cand, cap, h, r, count: 0, cap_count }
    }

    fn obstruction(&self, p: &[u16], mask: u16) -> bool {
        let lp = p.len();
        let lim = 1usize << lp;
        for sub in 1..lim {
            let l = sub.count_ones() as usize;
            if l > lp { continue; }
            let target = self.h + 1 - l;
            if target > 7 { continue; }
            let mut u: u32 = mask as u32;
            for i in 0..lp {
                if (sub >> i) & 1 != 0 { u |= p[i] as u32; }
            }
            let avail = self.full & !u;
            if self.alpha[avail as usize] as usize >= target {
                return true;
            }
        }
        false
    }

    fn visit(&mut self, p: &mut Vec<u16>, start: usize) {
        if self.count >= self.cap_count { return; }
        if p.len() == self.r {
            self.count += 1;
            return;
        }
        let nc = self.cand.len();
        for idx in start..nc {
            if self.count >= self.cap_count { return; }
            let (mask, ref verts) = self.cand[idx];
            let mut ok = true;
            for &v in verts {
                if self.cap[v] <= 0 { ok = false; break; }
            }
            if !ok { continue; }
            if self.obstruction(p, mask) { continue; }
            for &v in verts { self.cap[v] -= 1; }
            p.push(mask);
            self.visit(p, idx);
            p.pop();
            for &v in verts { self.cap[v] += 1; }
        }
    }

    fn run(&mut self) -> usize {
        let mut p = Vec::new();
        self.visit(&mut p, 0);
        self.count
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let path = args.get(1).map(|s| s.as_str()).unwrap_or("r36_16.g6");
    let cap_count: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(50);
    let text = fs::read_to_string(path).expect("graph6 file");
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    println!("graphs {}", lines.len());
    let t0 = Instant::now();
    let mut exist: Vec<Vec<usize>> = vec![Vec::new(); 8];
    let mut counts_by_r = vec![0usize; 8];
    for (gi, line) in lines.iter().enumerate() {
        let g = decode(line);
        if g.len() != 16 { continue; }
        for r in 1..=7usize {
            let mut s = Solver::new(&g, 5, r, cap_count);
            let c = s.run();
            if c > 0 {
                counts_by_r[r] += 1;
                if exist[r].len() < 20 { exist[r].push(gi); }
            }
        }
        if gi % 100 == 0 {
            eprintln!("progress {} time {:?} counts {:?}", gi, t0.elapsed(), counts_by_r);
        }
    }
    println!("counts_by_r {:?}", &counts_by_r[1..]);
    for r in 1..=7usize {
        println!("r={} graphs_with_extension={} examples={:?}", r, counts_by_r[r], exist[r]);
    }
    println!("time {:?}", t0.elapsed());
}
