"""Run with python3 -B Check.py. Standard library only."""
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Assertions required")

def bits(z):
    while z:
        yield (z & -z).bit_length()-1
        z &= z-1

def links(a,c):
    # 6,7 are the other corners. The common groups have fixed labels.
    base = [(6,7)]+[(6,i) for i in range(a)]+[(7,i) for i in range(a,a+c)]
    pairs = list(combinations(range(6),2))
    for mask in range(1<<15):
        E = [pairs[k] for k in bits(mask)]
        g = [0]*8
        for i,j in base+E:
            if g[i]&g[j]:
                break
            g[i] |= 1<<j
            g[j] |= 1<<i
        else:
            if min(map(int.bit_count,g))<2:
                continue
            if all(sum(((s>>i)^(s>>j))&1 for i,j in base+E)<=len(base+E)-2
                   for s in range(128)):
                yield E

def projections(E,k):
    # Direct spoke truth tables. Keep the external edge word for each projection.
    full = (1<<64)-1
    ones = [sum(1<<w for w in range(64) if w>>i&1) for i in range(6)]
    states = [full]
    for i,j in E:
        states = ([s & (ones[i]|ones[j]) for s in states] +
                  [s & ~(ones[i]&ones[j]) for s in states])
    out = defaultdict(list)
    for word,s in enumerate(states):
        assert s
        for i in reversed(range(k,6)):
            s = (s | (s>>(1<<i))) & ((1<<(1<<i))-1)
        out[s].append(word)
    return out

def allowed(x,y,n):
    mask = (1<<n)-1
    return int((x|y)&mask==mask) | (2*int(not (x&y&mask)))

def extends(a,b,c,F,G,H):
    for x,y,z in product(bits(F),bits(G),bits(H)):
        u = allowed(x,y,a)
        v = allowed(y>>a,z,b)
        w = allowed(x>>a,z>>b,c)
        if u and v and w and (u|v|w)==3:
            return True
    return False

def local():
    records = {}
    minimal = {}
    for a,c in product((1,2),repeat=2):
        rows = [(E,projections(E,a+c)) for E in links(a,c)]
        records[a,c] = rows
        fam = {f for _,r in rows for f in r}
        minimal[a,c] = [f for f in fam if not any(g!=f and g&f==g for g in fam)]
        print('groups, links, families, minimal',a,c,len(rows),len(fam),len(minimal[a,c]))
    for a,b,c in product((1,2),repeat=3):
        @lru_cache(None)
        def possible(f):
            return any(not extends(a,b,c,f,g,h)
                       for g,h in product(minimal[a,b],minimal[b,c]))
        counts = []
        for E,r in records[a,c]:
            words = [w for f,ws in r.items() if possible(f) for w in ws]
            if not words:
                continue
            paths = [(i,j) for i,j in combinations(range(len(E)),2)
                     if set(E[i])&set(E[j]) and all((w>>i ^ w>>j)&1 for w in words)]
            assert len(paths)>=2, (a,b,c,E,words)
            counts.append((len(words),len(paths)))
        print('a b c, supported links, max words, min paths',a,b,c,len(counts),
              max(w for w,p in counts),min(p for w,p in counts))


def scores():
    for a,b,c in product(range(5,13),range(4,13),range(5,13)):
        for x,y in product(range(1,min(a-3,b-2)+1),range(1,min(c-3,b-2)+1)):
            if (a==5 and x!=2) or (c==5 and y!=2):
                continue
            yield (a,b,c),(x,x+y,y)

def contribution(d,m,h,strong):
    t = d*d//4-1 if m==2 else 2*d-5+(d-5)**2//4
    if strong and d==8:
        t = min(t,12)
    f = d-m
    return 328*f+30*h-118*max(0,4*f+h-2*t)

@lru_cache(None)
def best(caps):
    return max(sum(1524*min(s,8-d)+contribution(d,m,h,s==0)
                   for d,m,h,s in zip(degrees,(1,2,1),codegrees,caps))
               for degrees,codegrees in scores())

def gap(n,M,k,caps):
    R = k+(k-3)**2//3
    return 1524*(2*M-8*n-8*k+2*R)+best(caps)-760*(n-k-3)-312

def arithmetic():
    for n,M in [(28,126),(29,130),(30,133)]:
        gaps = [gap(n,M,k,(k-2,)*3) for k in range(3,n-19)]
        assert max(gaps[2:])<0
        # If at most one path vertex has s=2, the other two have s<=1.
        single = max(gap(n,M,4,tuple(1+int(i==j) for i in range(3))) for j in range(3))
        # A second path gives a strong link at the third position.
        double = max(gap(n,M,4,tuple(2*int(i!=j) for i in range(3))) for j in range(3))
        assert max(single,double)<0
        improved = gap(n,M,3,(0,0,0))
        print('n M, gaps from k=3, two k=4 tests, final k=3',n,M,gaps,single,double,improved)
        if n in (29,30):
            ceiling = 129 if n==29 else 133
            assert gap(n,ceiling,3,(0,0,0))<0
            print('light triangle excluded through',ceiling,'gap',gap(n,ceiling,3,(0,0,0)))

if __name__=='__main__':
    local()
    arithmetic()
