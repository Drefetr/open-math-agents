"""H36-F20. All prices and bounds are integers."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from hashlib import sha256
import sys, tempfile, subprocess
if not __debug__: raise RuntimeError("Assertions must be enabled")
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'simultaneous_selection/round5'))
from PathRank import gain, DIGEST, SEEDS

def path_test():
    assert 3*2596>1524*20-760*30
    cases=[(2,14,3),(2,16,6),(3,18,3),(3,20,6),(3,22,9)]
    for r,drop in enumerate((24,26,28,28,28,28,26,22),4):
        cases.append((r,drop,3*r))
    worst=[]
    for r,drop,S in cases:
        n=31 if r==11 else 29
        lower=760*(n-r-3)+312
        upper=max(1524*(20-drop+24-sum(K))+sum(gain(k,i) for i,k in zip((1,2,1),K))
                  for K in product(range(5,13),range(4,13),range(5,13))
                  if min(K)>=8-r and 24-sum(K)<=S)
        assert upper<lower,(r,drop,S,lower,upper)
        worst.append(lower-upper)
    print('Path rank, minimum positive gap:',min(worst))

def positions(mask):
    while mask:
        i=mask&-mask
        yield i.bit_length()-1
        mask-=i

def choices(m,must):
    assert not must&~m
    free=m^must
    w=free
    while True:
        yield w|must
        if not w: break
        w=(w-1)&free

def read(path):
    data=Path(path).read_bytes().replace(b'\r\n',b'\n')
    assert sha256(data).hexdigest()==DIGEST
    seen=Counter()
    for line in data.splitlines():
        d,*fields=map(int,line.split())
        G=tuple(fields[:d])
        m,_,must,t,*paths=fields[d:]
        assert len(paths)==t
        if any((m|X).bit_count()<d for X in paths): continue
        seen[d]+=1
        yield G,m,must
    assert seen=={8:39,9:431}

@cache
def weak(G,i):
    edges=[(j,k) for j in range(9) for k in positions(G[j]) if j<k and i not in (j,k)]
    return any(sum(1 for j,k in edges if not ((word>>j)^(word>>k))&1)<=1
               for word in range(256))

def all_starts(G,m,tens):
    for v in range(9):
        if not (G[v]&~m) and not weak(G,v): continue
        z=(1<<v)|(511^m)
        while z!=511:
            old=z
            for i in positions(511^z):
                if (G[i]&z).bit_count()>=1+(tens>>i&1): z|=1<<i
            if z==old: break
        if z==511: yield v

def remainder(G,m,tens):
    C=list(all_starts(G,m,tens))
    widths=[7+(m>>i&1)+(tens>>i&1)-G[i].bit_count() for i in C]
    assert all(0<=x<=9 for x in widths)
    offset=sum(x.bit_count() for x in G)//2-72-m.bit_count()-tens.bit_count()
    return len(C),sum(widths),offset

@cache
def possible(n,p,h,offset):
    if not p: return True
    N=n-10
    M=4*n+10+offset
    for q in range(N+1):
        for L in range(min(3*q,M-65)+1):
            if q>2*L: continue
            H=h-(p-1)*q+min(2*L,L+q*q//3)
            if H<p*(4 if N-q<=19 else 3): continue
            deficient=max(0,(8*(N-q)-2*(M-L)+3)//4)
            cap=max(i for i in range(N-q+1)
                    if 4*i-i*i//3<=M-L-65 and 2*i<=M-L-65)
            if p*cap<deficient*max(0,p-6): continue
            if H<p*(deficient-cap): continue
            return True
    return False

TAGS=((2,2),(3,0),(3,1),(3,2),(3,3),(4,4))
P0=(168,264,346,212,186,168)
P29=(90,134,144,149,90,90)
P30=(15,20,24,26,15,15)
P31=(15,24,28,20,15,15)

def score(P,labels):
    return sum(P[TAGS.index(tag)] for tag in labels)

def large_test():
    minima={}
    for d in range(10,14):
        z=[]
        for l in range(d+1):
            q=d-l
            for labels in combinations_with_replacement(TAGS,l):
                if any(j>q or p-j>=l for p,j in labels): continue
                u=sum(p-j for p,j in labels)
                c=sum(j for p,j in labels)
                if u%2 or u//2>l*l//4 or c>q*(d-4): continue
                top=u//2+c+q*q//4
                z.append(2167*(d-8)-1380-score(P0,labels)-9*(2*top-3*d))
                assert score(P29,labels)+84*q*(1+(d>=11))<=1030*(d-8)-720
                if d==10:
                    assert score(P30,labels)<=200
                    assert score(P31,labels)<=240
        minima[d]=min(z)
    assert minima=={10:150,11:1962,12:3774,13:5586},minima
    assert 2167*20-1380*30-9*6<minima[11]
    print('Large star minima:',minima)

def local_test(path):
    counts=Counter()
    for G,m,must in read(path):
        d=len(G)
        tags=[(x.bit_count(),(x&m).bit_count()) for x in G]
        labels=[t for i,t in enumerate(tags) if bool(m>>i&1)==(d==8)]
        T=sum(v.bit_count() for v in G)-3*d
        if d==8:
            assert score(P0,labels)>=1380+9*T
            assert score(P29,labels)>=720
            assert score(P30,labels)>=120
            assert score(P31,labels)>=120
            continue
        # At a nine, any label absent at its opposite eight is impossible.
        if not set(labels)<=set(TAGS): continue
        assert score(P0,labels)+9*T<=2167-1380
        if score(P29,labels)>1030-720:
            assert score(P29,labels)<=1030-720+2*84
            for S in choices(m,must):
                if S.bit_count()<=1:
                    p,h,offset=remainder(G,m,S)
                    assert p and 4*29+10+offset<65
                    counts[29]+=1
        bad30=score(P30,labels)>40
        bad31=score(P31,labels)>60
        if not (bad30 or bad31): continue
        for S in choices(m,must):
            test=remainder(G,m,S)
            if bad30:
                assert not possible(30,*test),(G,m,S,test)
                counts[30]+=1
            if bad31:
                assert not possible(31,*test),(G,m,S,test)
                counts[31]+=1
    assert 29*720>1030*20 and 30*120>160*20 and 31*120>180*20
    print('Nine-link closed-star tests:',dict(sorted(counts.items())))

if __name__=='__main__':
    path_test()
    large_test()
    with tempfile.TemporaryDirectory() as tmp:
        if len(sys.argv)>1:
            path=Path(sys.argv[1])
        else:
            path=Path(tmp)/'seeds'
            subprocess.run([sys.executable,'-B',str(SEEDS),str(path)],check=True)
        local_test(path)
    print('H36-F20: orders 29,30,31 require witness excess at least 22.')
