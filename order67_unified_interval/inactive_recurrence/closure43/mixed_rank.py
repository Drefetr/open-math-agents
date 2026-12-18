"""Independent integer replay for MixedRank.md. Run with Python 3.10+."""
from itertools import combinations

if not __debug__:
    raise SystemExit("Enable assertions")

# n -> (multiplier of j, local lower bound, certified cut size, prices)
SMALL = {
  2:(2,9,9,dict(B20=1)),
  3:(4,16,12,dict(B20=1,B21=2,B31=2,D=1)),
  4:(223,781,15,dict(R1=25,R10=24,B21=2,D=43)),
  5:(601,1804,16,dict(R0=111,R15=22,B21=2,D=67)),
  6:(41,103,16,dict(R0=8,R14=1,D=6)),
  7:(13,28,16,dict(R12=3,B22=2,D=1)),
  8:(402,754,16,dict(R0=35,R15=8,R10=21,R13=62,B22=77,B21=55,B33=7,D=18,U5=14,U7=22)),
  9:(730,1136,15,dict(R0=17,R15=51,R1=122,R14=63,B22=126,B21=83,B33=20,D=21,U5=6,U7=68)),
  10:(464,650,15,dict(R12=167,R13=2,R14=99,B22=215,Q=98,B21=92,B33=46,U7=37)),
  11:(263,311,14,dict(R0=90,R13=15,R14=75,B22=124,Q=60,U7=7)),
}
GENERAL = [
    (102,(510,288,120),dict(R12=41,R14=24,R15=7,B22=48,Q=24)),
    (600,(3000,2232,528),dict(R12=256,R15=212,B22=420,B33=180,Q=111)),
]


def links(h):
    # Induced shortest odd cycle, plus arbitrary independent masks
    # on previous vertices for all remaining positions.
    def extend(L):
        if len(L)==h:
            if all(L): yield L
            return
        i=len(L)
        for mask in range(1<<i):
            nbr={x for x in range(i) if mask>>x&1}
            if all(not nbr&L[x] for x in nbr):
                yield from extend([row|({i} if x in nbr else set()) for x,row in enumerate(L)]+[nbr])
    for k in range(5,h+1,2):
        yield from extend([{(i-1)%k,(i+1)%k} for i in range(k)])


def dimension(L,E,Y):
    # On E, adjacent coordinates have opposite sign. All E-neighbours
    # of a selected interior position in Y have equal coordinates.
    edges={i:[(x,-1) for x in E&L[i]] for i in E}
    for y in Y:
        for i,j in combinations(L[y]&E,2):
            edges[i].append((j,1))
            edges[j].append((i,1))
    signs={}
    dim=0
    for i in E:
        if i in signs:continue
        signs[i]=1
        ok=True
        stack=[i]
        while stack:
            x=stack.pop()
            for y,m in edges[x]:
                if y in signs:
                    if signs[y]!=m*signs[x]:ok=False
                else:
                    signs[y]=m*signs[x]
                    stack.append(y)
        dim+=ok
    return dim


def rank_data(L,V,W,E):
    h=len(L)
    d=len(W)
    a={i:len(L[i]&W) for i in W}
    both=sum(a.values())
    cross=sum(len(L[i]&E) for i in W)
    r={}
    for mask in (0,1,10,12,13,14,15):
        Y={i for i in W if mask>>a[i]&1}
        z=sum(max(0,len(L[i]&E)-1) for i in Y)
        r[f'R{mask}']=both+3*cross-3*d-6*dimension(L,E,Y)-3*z
    for t,o in [(2,0),(2,1),(2,2),(3,1),(3,3)]:
        r[f'B{t}{o}']=sum(1 if i in V else -1 for i in W
                            if len(L[i])==t and a[i]==o)
    # Count leaves whose two other positions are both interior.
    credit=0
    for x,y in combinations(W,2):
        if y not in L[x] or len(L[x])!=2 or len(L[y])!=2:continue
        T=set(range(h))-{x,y}
        if len(T)==5 and all(len(L[i]&T)==2 for i in T):
            credit+=2
    r['Q']=credit-sum(a[i] for i in W if len(L[i])==4)
    return r,both,a


def verify():
    for h in (5,6,7):
        seen=used=0
        for L in links(h):
            S=set(range(h))
            if dimension(L,S,[]):continue
            robust=set()
            for i in S:
                T=S-{i}
                # With at most six remaining positions, at most one
                # nonbipartite component, plus at most one isolate.
                if dimension(L,T,[])==sum(not (L[j]&T) for j in T):
                    robust.add(i)
            for mask in range(1<<h):
                seen+=1
                E={i for i in S if mask>>i&1}
                W=S-E
                # Codegree four on an internal spoke forces the
                # 2+2 partition at this end.
                if any(len(L[i])==4 and not (
                    h==7 and all(len(L[j])==2 for j in L[i])
                    and all(len(L[j])==3 for j in S-L[i]-{i}))
                       for i in W): continue
                used+=1
                r,both,a=rank_data(L,robust,W,E)
                d=len(W)
                j=h-d
                for scale,floor,price in GENERAL:
                    assert min(price.values())>=0
                    assert scale*j>=floor[h-5]+sum(v*r[k] for k,v in price.items()),(L,E,r)
                for n,(scale,floor,claim,price) in SMALL.items():
                    if d>=n: continue
                    r['D']=both+n*d-2*d*d
                    for t in (5,7):
                        r[f'U{t}']=sum((n-d+a[i]>=t)-(d>=t) for i in W)
                    assert min(price.values())>=0
                    assert scale*j>=floor+sum(v*r[k] for k,v in price.items()),(n,L,E,r)
                    assert (n*floor+scale-1)//scale==claim
        print(h,seen,used)
    print('Mixed rank bounds verified, cut minima at orders 2 to 11',
          [v[2] for v in SMALL.values()])


if __name__=='__main__':verify()
