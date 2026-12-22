const ALL: u16 = (1 << 14) - 1;
const FLOOR: [i16; 14] = [0,0,0,0,0,0,0,0,0,52,63,74,84,95];
fn bits(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 { return None; }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}
fn bit(i: usize) -> u16 { 1 << i }
fn count(mask: u16) -> i16 { mask.count_ones() as i16 }
fn cap_choices(h: i16) -> Vec<i16> {
    (0..=8).rev().filter(|&c| {
        let b=c+h;
        (6..=11).contains(&b) && b+c<=17 && (b!=11 || c>=1)
    }).collect()
}
fn grouped_supports(graph:&[u16;14], c:&[i16;14]) -> Vec<u16> {
    let mut groups=vec![vec![0]];
    for v in 1..11 {
        if let Some(group)=groups.iter_mut().skip(1).find(|g| graph[g[0]]==graph[v] && c[g[0]]==c[v]) {
            group.push(v);
        } else { groups.push(vec![v]); }
    }
    for v in 11..14 {groups.push(vec![v]);}
    fn visit(graph:&[u16;14], groups:&[Vec<usize>], selected:u16, result:&mut Vec<u16>) {
        if groups.is_empty(){result.push(selected);return;}
        let group=&groups[0];
        visit(graph,&groups[1..],selected,result);
        if graph[group[0]]&selected!=0 {return;}
        let mut plus=selected;
        for &v in group {
            plus|=bit(v);
            visit(graph,&groups[1..],plus,result);
        }
    }
    let mut result=Vec::new();
    visit(graph,&groups,0,&mut result);
    result
}
#[derive(Debug, Default)]
struct Stats {profiles: usize, cuts: usize, completions: usize, pretyped: usize, typed: usize,
              intrinsic: usize, probes: usize, coverage: usize}
#[derive(Clone, Copy)]
struct Profile { deficit: i16, loss: i16, high: i16 }
struct Census {
    adj:[u16;14], c:[i16;14], h:[i16;14], chosen:[usize;10], rows:[u16;10],
    profiles:Vec<Profile>, domains:[Vec<i16>;14], stats:Stats, minimum:i16,
}
impl Census {
    fn new() -> Self {
        let mut adj=[0;14]; adj[0]=2046;
        let mut c=[0;14];c[0]=1;
        let mut h=[0;14];h[0]=10;
        let domains=std::array::from_fn(|d|cap_choices(d as i16));
        let mut profiles=vec![];
        for deficit in 1..=8 {
            for loss in 1..=40 {
                let high=2+2*deficit-loss;
                let b=8-deficit+high;
                if (1..=4).contains(&high) && (6..=9).contains(&b) {
                    profiles.push(Profile{deficit,loss,high});
                }
            }
        }
        Self {adj,c,h,chosen:[0;10],rows:[0;10],profiles,domains,stats:Stats::default(),minimum:99}
    }
    fn types(&mut self, depth:usize, first:usize, deficit:i16, loss:i16) {
        if depth==10 {
            let mut suffix=[0;11];
            for i in (0..10).rev() {suffix[i]=suffix[i+1]+self.h[i+1]-1;}
            if (6-suffix[0]).max(0)>18-deficit || loss>22+deficit {return;}
            self.stats.profiles+=1;
            if self.stats.profiles%1000==0 {
                eprintln!("{:?}",self.stats);
            }
            self.cut(0, &suffix, &mut [0;3], 18-deficit, 22+deficit-loss);
            return;
        }
        for p in first..self.profiles.len() {
            let Profile {deficit:d,loss:l,high}=self.profiles[p];
            if deficit+d>18 || loss+l>40 {continue;}
            self.c[depth+1]=8-d;
            self.h[depth+1]=high;
            self.chosen[depth]=p;
            self.types(depth+1,p,deficit+d,loss+l);
        }
    }
    fn cut(&mut self, depth:usize, suffix:&[i16;11], cols:&mut [i16;3], shortage:i16, excess:i16) {
        if cols.iter().map(|v|(2-v).max(0)).sum::<i16>()>shortage+suffix[depth] ||
            cols.iter().map(|v|(v-2).max(0)).sum::<i16>()>excess {return;}
        if depth==10 {
            if !self.canonical_cut() { return; }
            self.stats.cuts+=1;
            let mut options=vec![];
            if !self.b_leaf_present() { for u in 11..14 { for v in u+1..14 { if self.adj[u]&self.adj[v]==0 {options.push((u,v));} } } }
            self.complete(&options,0);
            return;
        }
        let v=depth+1;
        let start=if depth>0 && self.chosen[depth]==self.chosen[depth-1] {self.rows[depth-1]} else {0};
        for m in start..8 {
            if count(m)!=self.h[v]-1 {continue;}
            if bits(m).any(|j|cols[j]>=2+excess || (0..j).any(|i|self.adj[11+i]==self.adj[11+j] && m&bit(i)==0)) {continue;}
            self.rows[depth]=m;
            self.adj[v]=1|(m<<11);
            for j in bits(m) { cols[j]+=1; self.adj[11+j]|=bit(v); }
            self.cut(depth+1,suffix,cols,shortage,excess);
            for j in bits(m) { cols[j]-=1; self.adj[11+j]^=bit(v); }
        }
    }
    fn canonical_cut(&self) -> bool {
        for permutation in [[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]] {
            let mut normalized=self.rows.map(|row| {
                bits(row).fold(0,|mask,j| mask|bit(permutation[j]))
            });
            let mut start=0;
            while start<normalized.len() {
                let mut end=start+1;
                while end<normalized.len() && self.chosen[end]==self.chosen[start] {end+=1;}
                normalized[start..end].sort_unstable();
                start=end;
            }
            if normalized<self.rows {return false;}
        }
        true
    }
    fn b_leaf_present(&self)->bool {(1..11).any(|v|self.c[v]==7 && self.h[v]==2)}
    fn complete(&mut self, allowed:&[(usize,usize)], depth:usize) {
        if depth==allowed.len() { self.completed(); return; }
        let (u,v)=allowed[depth];
        self.complete(allowed,depth+1);
        if self.adj[u]&self.adj[v]!=0 {return;}
        self.adj[u]|=bit(v);
        self.adj[v]|=bit(u);
        self.complete(allowed,depth+1);
        self.adj[u]^=bit(v);
        self.adj[v]^=bit(u);
    }
    fn completed(&mut self) {
        self.stats.completions+=1;
        for v in 11..14 {
            self.h[v]=count(self.adj[v]);
            let caps=&self.domains[self.h[v] as usize];
            if caps.is_empty() {return;}
            self.c[v]=caps[0];
        }
        let possible=grouped_supports(&self.adj,&self.c);
        let maximum: [i16;8] = std::array::from_fn(|m| bits((m as u16)<<11).map(|v|self.c[v]).sum());
        let mut tables=vec![];
        if self.b_leaf_present(){
            let z=(1..11).filter(|&v|self.h[v]==1).count() as i16;
            let extra=(1..11).map(|v|(self.h[v]-2).max(0)).sum::<i16>();
            let total_h=self.h[11..].iter().sum::<i16>();
            let require=(18+z).max(28+extra-total_h);
            if maximum[7]<require {return;}
            tables.push(vec![(ALL^2047, require)]);
        }
        for mark in 1..11 {
            if (mark+1..11).any(|later| self.adj[later]==self.adj[mark]&&self.c[later]==self.c[mark]) {continue;}
            let b=self.h[mark]+self.c[mark];
            if b<7 {continue;}
            let mut min=[120;8];
            for &set in &possible {
                if set&bit(mark)!=0 {continue;}
                let outside=(set>>11) as usize;
                if min[outside]<=0 {continue;}
                let cross=count(set&self.adj[mark]);
                let lost=self.h[mark]-cross;
                let t=count(set);
                let lo=(b+lost).max(9);
                if lo>13 {continue;}
                let mut required=120;
                let mut raw_hi=0;
                let mut static_c=0;
                for v in bits(set) {raw_hi+=self.h[v];if v<11 {static_c+=self.c[v];}}
                let mut extra=0;
                let mut short=0;
                for v in bits(ALL^set^bit(mark)) {
                    let hh=count(self.adj[v]&set);
                    extra+=(hh-2).max(0);
                    short+=(2-hh).max(0);
                }
                for n in lo.max(t)..=13 {
                    let moves=n-b;
                    if t>self.h[mark]+2*moves-lost {continue;}
                    let r=(self.c[mark]-moves+lost).max(0);
                    if t+r>n {continue;}
                    let f=FLOOR[n as usize];
                    let cap=5*n+28+t-r-f-short;
                    let needed=(8*t-cap).max(f+extra+(cross+r-2).max(0)-5*(n-t)-raw_hi)-static_c;
                    required=required.min(needed);
                }
                if required<=maximum[outside] {min[outside]=min[outside].min(required);}
                if min[0]<=0 {break;}
            }
            if min[0]<=0 {continue;}
            let group:Vec<(u16,i16)>=min.iter().enumerate().filter_map(|(m,&v)|{
                (v<=maximum[m]).then_some(((m as u16)<<11,v))
            }).collect();
            if group.is_empty(){return;}
            tables.push(group);
        }
        self.stats.pretyped+=1;
        self.assign(11,&possible,&tables);
    }
    fn assign(&mut self, v:usize, possible:&[u16], tables:&[Vec<(u16,i16)>]) {
        if !tables.iter().all(|line|line.iter().any(|&(m,required)|bits(m).map(|j|self.c[j]).sum::<i16>()>=required)) {return;}
        if v==14 {self.terminal_probes(possible);return;}
        let caps=self.domains[self.h[v] as usize].clone();
        for &c in &caps {self.c[v]=c;self.assign(v+1,possible,tables);}
        self.c[v]=caps[0];
    }
    fn terminal_probes(&mut self, possible:&[u16]) {
        self.stats.typed+=1;
        let b: [i16;14]=std::array::from_fn(|v|self.c[v]+self.h[v]);
        let intrinsic: [i16;14]=std::array::from_fn(|v|{
            if b[v]==10&&self.c[v]==8 {2} else if b[v]==11&&self.c[v]==7 {4} else {0}
        });
        let needed=|f:&[i16;14]| -> i16 {(1..14).map(|v|(f[v]-if v<11{3}else{0}).max(0)).sum()};
        if needed(&intrinsic)>12 {self.stats.intrinsic+=1;return;}
        let mut exclusive=[0;14];
        for mark in (1..14).rev() {
            if b[mark]<7 {continue;}
            if mark<11 { if let Some(later)=(mark+1..11).find(|&v|self.adj[v]==self.adj[mark]&&self.c[v]==self.c[mark]) {exclusive[mark]=exclusive[later];continue;} }
            let mut best=99;
            for &set in possible {
                if set&bit(mark)!=0 {continue;}
                let cross=count(self.adj[mark]&set);
                let lost=self.h[mark]-cross;
                let t=count(set);
                let mut raw=0;
                let mut delta=0;
                for v in bits(set) {raw+=b[v];delta+=8-self.c[v];}
                let mut short=0;
                let mut extra=0;
                for v in bits(ALL^set^bit(mark)) {
                    let k=count(self.adj[v]&set);
                    extra+=(k-2).max(0);
                    short+=(2-k).max(0);
                }
                for n in (b[mark]+lost).max(t).max(9)..=13 {
                    let moves=n-b[mark];
                    if t>self.h[mark]+2*moves-lost {continue;}
                    let r=(self.c[mark]-moves+lost).max(0);
                    if t+r>n {continue;}
                    let f=FLOOR[n as usize];
                    if raw+5*(n-t)-extra-(r+cross-2).max(0)<f {continue;}
                    let budget=5*n+28+t-r-delta-f;
                    if short>budget {continue;}
                    best=best.min((r-budget).max(0));
                }
                if best==intrinsic[mark] {break;}
            }
            if best==99 {return;}
            exclusive[mark]=best;
        }
        self.stats.probes+=1;
        let demand=needed(&exclusive);
        self.minimum=self.minimum.min(demand);
        if demand<=12 {self.stats.coverage+=1;println!("survivor adj {:?} c {:?} exclusive {:?}",self.adj,self.c,exclusive);}
    }
}
fn main(){
    let mut census=Census::new();
    census.types(0,0,0,0);
    println!("{:?}, minimum {}",census.stats,census.minimum);
}
