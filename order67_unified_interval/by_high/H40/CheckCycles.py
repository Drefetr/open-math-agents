"""Independent integer checks for Cycles.md. No graph census used here."""
from itertools import combinations, product
from pathlib import Path
import csv
from hashlib import sha256

if not __debug__:
    raise RuntimeError("Assertions required")

here = Path(__file__).resolve().parent

def check_pairs():
    # The paths may use at most one extra position. Direct entry
    # at the opposite source is forbidden for a nonedge between them.
    count = 0
    for ha,hb,extra,one_a,one_b in product(range(5),range(5),
                                           (-1,0,1),range(2),range(2)):
        if (not ha and extra != 0) or (not hb and extra != 1):
            continue
        def odd(da,db):
            nxt = {5*i+j:5*i+(j+d)%5
                   for i,d in enumerate((da,db)) for j in range(5)}
            nxt[0] = 10 if extra == 1 else 5+hb
            nxt[5] = 10 if extra == 0 else ha
            if extra != -1:
                nxt[10] = (ha,5+hb)[extra]
            seen = set()
            p = 0
            while p not in seen:
                seen.add(p)
                p = nxt[p]
            assert p == 0 and 5 in seen
            return len(seen)%2
        if not odd(1,1) or (one_a and not odd(-1,1)) or (one_b and not odd(1,-1)):
            continue
        count += 1
        assert not one_a or (not ha and extra == 0)
        assert not one_b or (not hb and extra == 1)
    assert count > 0
    cases=0
    for a in (1,2,3):
        b=6-a
        for rows in product(range(1<<b),repeat=a):
            if max(r.bit_count() for r in rows)>2:
                continue
            if max(sum(r>>i&1 for r in rows) for i in range(b))>2:
                continue
            missing={(i,j) for i,r in enumerate(rows) for j in range(b) if not r>>j&1}
            assert len({i for i,j in missing})+len({j for i,j in missing})>=4
            cases+=1
    print("Nonedge patterns and six-position matrices",count,cases)
    for h in range(5,12,2):
        chords = [(i,j) for i,j in combinations(range(h),2) if min(j-i,h+i-j)>=3]
        if chords:
            assert 2*h <= 7*(h-5)

def populations():
    p = here/'Populations.csv'
    assert sha256(p.read_bytes()).hexdigest()=='cd20d1fae46118d4e1e0808f7a616aecf373d9e7d1eb5d339201e261ec38adb7'
    table = {125:{},126:{}}
    with p.open() as f:
        rows = csv.reader(f)
        assert next(rows)==['edges','id','n8','n9','n10','n11','n12']
        for row in rows:
            M,key,*n=map(int,row)
            assert len(n)==5 and min(n)==0 and n[-1]==0 and sum(n)==27
            assert sum(d*k for d,k in enumerate(n,8))==2*M
            assert key not in table[M] and n not in table[M].values()
            table[M][key]=n
    assert sorted(table[125])==[41,51,52,53,54,62,63,64]
    assert len(table[126])==49
    return table

def tests(M,n):
    l,n9,n10,n11,_=n
    before=set()
    after=set()
    for u,v in product(range(n10+1),range(n11+1)):
        s=u+v
        m=n9+n10+n11-s
        G=n10-u+2*(n11-v)
        # A single cycle has length 5,7,9,11. Allow all even
        # increments through six per single. Z is cheapest at 0.
        for L in range(0,6*(27-s)+1,2):
            b=135-M+5*s+L
            r=min(G,10*s,b)
            if 3*b-2*r>m+10*s:
                continue
            assert s<=3
            before.add((s,L,r))
            r=min(r,5*s)
            if 2*(4*b-3*r)<=2*(m+10*s)+7*L:
                after.add((s,L,r))
    assert not after
    return before

def main():
    check_pairs()
    t=populations()
    for M,data in t.items():
        for j,n in data.items():
            pre=tests(M,n)
            if M==125:
                assert pre and {s for s,L,r in pre} <= {1,2}
                for s,L,r in pre:
                    need=(3*(10+5*s+L)-(27-n[0]-s)-10*s+1)//2
                    assert L<=6 and need>=8+(j in (53,54,63,64))
                    assert need>5*s
        print("Triangle equality excluded",M,len(data))
    count=0
    for u,v,w in product(range(28),repeat=3):
        e=u+2*v+3*w
        if u+v+w<=27 and e<=36 and e%2==0:
            tests(108+e//2,[27-u-v-w,u,v,w,0])
            count+=1
    print("Degree histograms checked",count)

if __name__=='__main__':
    main()
