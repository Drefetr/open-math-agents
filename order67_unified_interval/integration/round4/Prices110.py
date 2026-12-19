"""Independent local prices. No imports from the historical implementations."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions")

# Private.md uses the trivial 40 at (8,16). Do not rely on 27 here.
CAP = {8: (17, [21]), 9: (13, [18,26,30]), 10: (8, [24,30,33,35]),
       11: (5, [22,26]), 12: (2, []), 13: (0, [])}
P = {8:30, 9:60, 10:60, 11:45, 12:-200}
MINIMUM = (60,0,0,78)

@cache
def coverage(d, added=0, private=0):
    zmax, caps = CAP[d]
    values = []
    for z in range(added,zmax+1):
        reached = 42+added-z
        limit = caps[zmax-z] if zmax-z<len(caps) else d*min(5,14-d)
        values.append(3*reached-min(reached,limit-private))
    return min(values)

@cache
def price(d,b):
    return P[d]-F(51*b,13-d)

@cache
def pay(d, partners):
    # Each entry is (degree, bare-degree, actual intersection, blocked).
    opt = [p for p,b,h,block in partners if h<=1 and not block]
    gains = [coverage(d,sum(h==0 for p,b,h,block in partners))-coverage(d)]
    for n in range(1,min(13-d,len(opt))+1):
        for group in combinations(opt,n):
            gains.append(coverage(d+n)-coverage(d)-2*sum(13-p for p in group))
    if d in (9,10) and any(h==1 or (h==2 and b<=1) for p,b,h,block in partners):
        gains.append(coverage(d,0,1)-coverage(d))
    return F(30*max(gains),13-d)

def independent(row):
    # Enumerate pair intersections directly. Relax the triple cell.
    # Some t>=1 is possible only if every h>=1 and union at t=1 fits.
    k=len(row)
    pairs=list(combinations(range(k),2))
    D=sum(d for d,b in row)
    for hs in product(range(7), repeat=len(pairs)):
        loss=sum(hs)
        if loss>=7 or D-loss>25-k:
            continue
        triple=k==3 and min(hs)>0 and D-loss<25-k
        links=[[] for _ in row]
        ones=[[] for _ in row]
        for (i,j),h in zip(pairs,hs):
            for v,x in ((i,j),(j,i)):
                links[v].append((x,h))
                if h==1:
                    ones[x].append(v)
        choices=[]
        for x,(_,b) in enumerate(row):
            limit=len(ones[x]) if triple and b else min(b,len(ones[x]))
            choices.append([s for n in range(limit+1) for s in combinations(ones[x],n)])
        for blocked in product(*choices):
            credit=0
            for v,(d,_) in enumerate(row):
                credit+=pay(d,tuple((*row[x],h,v in blocked[x]) for x,h in links[v]))
            yield 30*loss+credit

def raw(k,j,D,L):
    union=25-k+j*(j>1)
    h=max(0,D-union)
    return 30*(h+max(0,D-2*union))+12*max(0,L-2*h)

def check_small():
    assert [coverage(d) for d in CAP]==[52,63,75,84,96,113]
    types=[(d,b) for d in P for b in range(d-7)]
    for d,b in types:
        for s in range(14-d):
            assert ((13-d-s)*(60*d-price(d,b))+660*(d-8)-51*b+450*s
                    <=690+30*coverage(d))
        assert 30*d-price(d,b)>=210
    assert 7*30+60-3*max(P.values())>78
    for k in range(4):
        n=0
        best=10**6
        for row in combinations_with_replacement(types,k):
            net=60-sum(price(*x) for x in row)
            if k<=1:
                best=min(best,net)
                continue
            for cost in independent(row):
                best=min(best,cost+net)
                n+=1
            for j in range(2,k+1):
                for marked in combinations(row,j):
                    cost=raw(k,j,sum(d for d,b in row),sum(d for d,b in marked))
                    best=min(best,cost+net)
        print('contacts',k,'intersection tests',n,'floor',best)
        assert best==MINIMUM[k],(best,k)

def costs():
    # For each population size and degree sum, compute its maximum
    # incidence price. This retains degrees 10,11,12 in both parts.
    maxima=[{0:0}]
    for k in range(1,14):
        nxt={}
        for total,p in maxima[-1].items():
            for d,q in P.items():
                nxt[total+d]=max(nxt.get(total+d,-10**6),p+q)
        maxima.append(nxt)
    C={}
    for k in range(14):
        for j in range(k+1):
            v=min(raw(k,j,L+R,L)+60-p-q for L,p in maxima[j].items()
                  for R,q in maxima[k-j].items())
            C[k,j]=max(v,MINIMUM[min(k,3)])
            assert C[k,j]>=78*(k-2)
            if k>=4:
                assert C[k,j]>=210*k-690
                if not j:
                    assert C[k,j]>=270+240*(k-4)
    return C

def base(k):
    return MINIMUM[k] if k<=3 else 270+240*(k-4)

if __name__=='__main__':
    check_small()
    C=costs()
    for k in range(14):
        print('k',k,'costs',*(C[k,j] for j in range(k+1)))
    print('minimum signed difference',min((C[k,j]-base(k),k,j) for k,j in C))
