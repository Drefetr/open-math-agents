"""Exact incidence and Venn certificates at a=28, H=39. Standard library."""
from itertools import combinations_with_replacement as multisets, product
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Enable asserts")

# mark,U,V, p8..p12,R,g, a8..a12, b8..b11,H, t,v,s,C
# mark=0 means valid only if m=0.
prices = (
(0, 9870, 9870, 22466, 35015, 39480, 38540, 36360, 59220, 0, 0, 2985, 3120, 2180, 0, 0, 350, 0, 0, 3630, 205390, 193450, 135454, 233120),
(1, 1620, 1620, 3483, 5589, 6399, 6399, -4941, 9558, 1701, 0, 489, 652, 978, 0, 0, 71, 64, 0, 441, 34101, 32145, 22437, 39285),
(1, 12220, 12220, 24440, 39903, 45308, 43898, -45872, 66176, 14382, 0, 3355, 4408, 2998, 0, 0, 474, 0, 0, 3404, 257372, 243952, 171080, 305500),
(1, 2640, 2640, 5182, 8500, 9630, 9250, 8670, 13980, 3190, 0, 720, 960, 580, 0, 0, 85, 0, 0, 720, 55610, 52730, 37058, 66490),
(1, 360, 1080, 1938, 2874, 3354, 3594, 2514, 5508, 2187, 0, 118, 160, 240, 0, 0, 0, 0, 0, 120, 14766, 14286, 9582, 15870),
(1, 18780, 56340, 77868, 121335, 137440, 137160, 137160, 212280, 124543, 0, 2955, 280, 0, 0, 0, 0, 0, 0, 5700, 772080, 760260, 523092, 944040),

(1, 10, 10, 10, 20, 20, 20, 20, 30, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 210, 210, 150, 300),
(1, 10, 30, 36, 60, 70, 70, 70, 110, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 420, 420, 284, 530),
)
Z = {8:17, 9:13, 10:8, 11:5, 12:2, 13:0}
caps = {8:[21], 9:[18,26,30], 10:[24,30,33,35], 11:[22,26], 12:[], 13:[]}
D = range(8,13)


def floor(d, q):
    i = q - (39-Z[d])
    assert i >= 0
    cap = caps[d][i] if i < len(caps[d]) else d*min(5,14-d)
    return max(q, 2*q-cap)


def cuts():
    for row in prices:
        mark,U,V,*_,R,g,a8,a9,a10,a11,a12,b8,b9,b10,b11,H,t,v,s,C = row
        yield mark,t,2*v,s,g,28*C+39*R


def allows(e, B, u, m):
    return all(t*e + b*B + s*u + g*m <= rhs
               for mark,t,b,s,g,rhs in cuts() if mark or not m)


def verify(row):
    mark,U,V,*P,R,g,a8,a9,a10,a11,a12,b8,b9,b10,b11,H,t,v,s,C = row
    A = [a8,a9,a10,a11,a12]
    B = [b8,b9,b10,b11,0]
    assert len(P)==5 and min(U,V,H,*A,*B)>-1
    F = {d:min(q*V+floor(d,q)*U for q in range(39-Z[d],40)) for d in Z}
    for d in Z: # Includes d=13, with zero exterior slots
        for u in range(14-d):
            n = 13-d-u
            for l in range(d-7):
                gain = 0
                if n:
                    gain = n*((U+V)*d-P[d-8]+(l>=1)*A[d-8]+(l>=2)*B[d-8])
                gain += H*4*max(0,l-1)
                assert gain+t*(d-8-l)+v*l+s*u <= F[d]+C,(d,u,l)

    @lru_cache(None)
    def fee(d, partners):
        # Numerators at common scale 60. The mode m=0 uses private groups.
        low = 10**12
        for q in range(39-Z[d],40):
            w = floor(d,q)
            for r in range(1,len(partners)+1):
                a = sum(13-p for p in partners[-r:])
                gain = a+1-r
                if not mark:
                    gain = min(a,13-d) if r==1 else min(a-1,a//2+12-d)
                if d+r>13 or q+gain<39-Z[d+r]:
                    w = 10**6
                    break
                w = max(w,min(floor(d+r,j) for j in range(39-Z[d+r],min(39,q+gain)+1))-a)
            if w<=5*d:
                low = min(low, q*V+w*U)
        assert low>=F[d]
        return (low-F[d])*(60//(13-d))

    # An intersection gets state 0 (empty), 1/2/3 (one common, bit
    # mask of bare incidences), or 4 (two or more common). We may
    # round a singleton with no bare incidences down to empty.
    for k in range(14):
        for p in multisets(D,k):
            target = 60*(sum(P[d-8] for d in p)-R)
            if k>=6:
                assert 60*V*(sum(p)-28) >= target+60*g*k
                continue
            for j in range((k+1) if mark else 1):
                h = max(0,sum(p)-28+k-(j if j>=2 else 0))
                T = max(0,sum(p)-2*(28-k+j))
                M = max(0,sum(p[:j])-(h if j==1 else 2*h-T))
                need = target+60*g*j
                if 60*(V*h+U*T)+24*V*M>=need:
                    continue
                assert k in (2,3) and j<=1,(k,p,j,need)
                pairs = [(i,r) for i in range(k) for r in range(i)]
                for cells in product(range(5),repeat=len(pairs)):
                    if any((m&1 and p[i]==8) or (m&2 and p[r]==8)
                           for m,(i,r) in zip(cells,pairs)):
                        continue
                    allowed = [[] for _ in p]
                    flags = [0]*k
                    for m,(i,r) in zip(cells,pairs):
                        if m==4:
                            continue
                        if m&1: flags[i]+=1
                        else: allowed[r].append(p[i])
                        if m&2: flags[r]+=1
                        else: allowed[i].append(p[r])
                    pay = sum(fee(d,tuple(sorted(w))) for d,w in zip(p,allowed))
                    for tri in range(3 if k==3 else 1):
                        # tri may even be positive in a cell rounded to zero
                        eta = max(h, 2*tri+sum(max(0,(m>0)+(m==4)-tri) for m in cells))
                        cost = 60*(V*eta+U*tri)+24*V*max(0,sum(p[:j])-eta)
                        credit = H*min(cells.count(3), 2 if tri else 3)
                        for d,f in zip(p,flags):
                            if f: credit+=A[d-8]
                            if f>=2 and not tri: credit+=B[d-8]
                        assert cost+pay+60*credit>=need,(p,j,cells,tri,cost,pay,credit,need)


if __name__=='__main__':
    for index,(row,cut) in enumerate(zip(prices,cuts())):
        verify(row)
        print(index,cut)
    for S in (44,42):
        for B in range((S-18)//2+1):
            rem = [(m,u) for m in (0,*range(5,35)) for u in range(35-m)
                   if allows(S-2*B,B,u,m)]
            if rem:
                print(S,B,'max m',max(m for m,u in rem),'max u',max(u for m,u in rem))
