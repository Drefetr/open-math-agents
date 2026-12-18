"""Exact necessary-condition checks for a common nonneighbourhood of size 33."""
from functools import cache
from itertools import combinations_with_replacement, product

def maximal(mask):
    """All maximal intersecting families on this nonempty support."""
    families = [(mask,)]
    i = mask
    while i:
        j = mask ^ i
        if i < j:
            families = [F + (k,) for F in families for k in (i, j)
                        if all(k & u for u in F)]
        i = (i-1) & mask
    return families

@cache
def populations(n, total, cap=5):
    """All decreasing positive partitions of total into n parts at most cap."""
    if n == 0:
        return [()] if total == 0 else []
    return [(k,) + tail for k in range(min(cap,total-n+1),0,-1)
            if total <= k*n for tail in populations(n-1,total-k,k)]

def pairs(t):
    return t*(t-1)//2

def passes(H, q, ell, h):
    # ell counts low residual vertices and h the high positions at each root
    g = H-38+ell
    l = 29-g
    r = tuple(qi-hi for qi,hi in zip(q,h))
    if sum(r) < l or sum(h) < g:
        return False
    E = 20 if H == 43 else 14
    # C_a - E + 10(L-a) for a>=24 with E>=20 at 24, E>=14 elsewhere
    I = max((24,30,34,40,46,50,56,62,68,72,78)[a-24]
            -(20 if a == 24 else 14)+10*(67-H-a) for a in range(24,68-H))
    B = I//2-(4 if ell==8 else 0)
    F = tuple((61,73,82)[qi-10] for qi in q)
    for j in range(5):
        mj = sum(max(0,h[i]+h[j]-g) for i in range(5) if i!=j)
        if F[j] > 8 + 12*h[j]-mj+4*r[j]:
            return False
        # Low outsiders with at most one available high anchor
        z = (17,8,3)[q[j]-10]-ell
        J = [i for i in range(5) if i!=j and h[i]>=g-1]
        for mask in range(1<<len(J)):
            A = [i for bit,i in enumerate(J) if mask>>bit & 1]
            need = l-r[j]-sum(r[i] for i in range(5) if i!=j and i not in A)
            avail = min(h[j],sum(g-h[i] for i in A))
            if need > B+z+(14-q[j])*avail:
                return False
    # Balancing high multiplicities maximises both contributions.
    k, rem = divmod(sum(h),g)
    high = (k,)*(g-rem)+(k+1,)*rem
    hmatch = sum(10-pairs(5-t) for t in high)
    hpaths = sum(t*(13-t) for t in high)
    for low in populations(l,sum(r)):
        if 40+hpaths+sum(t*(5-t) for t in low)-E < sum(F):
            continue
        weights = sorted((t*u for i,t in enumerate(low) for u in low[:i]
                          if t+u <= 5), reverse=True)
        if 4*sum(q)-130 > hmatch+sum(map(pairs,low))+sum(weights[:B]):
            continue
        return True
    return False

def survivors(H):
    for q in combinations_with_replacement(range(10,13),5):
        if sum(q)<55:
            continue
        for ell in range((8 if q[-1]==11 else 3)+1):
            g=H-38+ell
            for h in product(*(range(2*qi-17,min(qi,g)+1) for qi in q)):
                if any(q[i]==q[i+1] and h[i]>h[i+1] for i in range(4)):
                    continue
                if passes(H,q,ell,h):
                    yield q,ell,h

if __name__ == '__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    assert [len(maximal(2**k-1)) for k in range(1,6)] == [1,2,4,12,81]
    assert sum(len(maximal(mask)) for mask in range(1,32)) == 206
    print('H   tuples   max_sum   min_low')
    for H in range(33,44):
        cases = list(survivors(H))
        for q,ell,h in cases:
            assert H >= 37 and sum(q) <= 57
            if q[-1] == 12:
                assert H >= 42 and ell == 3
            else:
                assert ell >= max(3,45-H)
        print(H, len(cases), max((sum(q) for q,e,h in cases),default='-'),
              min((e for q,e,h in cases),default='-'))
