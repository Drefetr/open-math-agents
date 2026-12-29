"""Independent upper envelopes for absence of an induced four-edge,
eight-isolate exposure. No imports from the primary scan.
"""
from fractions import Fraction
from itertools import combinations_with_replacement


def deficiency(extra=False):
    """Minimum edge lower bounds from deficiency via supporting lines."""
    prev = [0]
    bounds = []
    for r in range(1, 19):
        cur = [0]
        for n in range(1, len(prev) + r + 1):
            # For the degree distribution, sum g(d) <= 0.
            # Hence 2e/n >= min_d [d + t*g(d)] for any t >= 0.
            rows = [(d, 2*(d*d+prev[n-1-d])-n*d) for d in range(r+1)
                    if 0 <= n-1-d < len(prev)]
            if not rows or min(g for d,g in rows) > 0:
                break
            slopes = {Fraction(0)}
            for (x,g), (y,h) in combinations_with_replacement(rows, 2):
                if g > h:
                    slopes.add(Fraction(y-x, g-h))
            mean = max(min(d+t*g for d,g in rows) for t in slopes)
            value = -((-n*mean)//2)
            if extra and r == 8 and n in (25,26):
                value = max(value, {25:46,26:52}[n])
            cur.append(value)
        prev = cur
        bounds.append(len(cur)-1)
    assert bounds[8] <= 44
    return bounds


def orders():
    # Generate attainable lower bounds forward instead of splitting each target.
    T = {3:8, 12:60, 24:159, 26:176, 28:193, 29:200, 30:210, 31:220}
    for q in range(3, 143):
        T[q+1] = max(T.get(q+1, 0), T[q]+4)
        for p in range(3, q+1):
            T[p+q] = max(T.get(p+q, 0), T[q]+T[p]+p+1)
    assert all(T[q] > 8*q-12 for q in range(112, 143))
    assert T[31]+32 >= 8*31
    return T


def limit(b):
    # Solve for an upper bound on D from the two rows,
    # then eliminate the independent size in F.
    def oneway(a,c):
        costs = [a+c+4*(b+3*j-a) for j in range(b) if 4*j+8 <= a]
        return (a*(b-c)+sum(costs))//len(costs) if costs else 6*b
    D = max(min((3*(a+c)+6*b)//2, oneway(a,c), oneway(c,a))
            for a in range(1,b-1) for c in range(1,b-1))
    n = max(5*b, 44+D)
    for s in range(15,b-2):
        offsets = [6*(s-2*b+2-j) for j in range(b) if 2*j+8 <= s]
        residual = (b*s-sum(offsets))//(2*len(offsets))
        n = max(n, 2*s+min(D,residual))
    return n


def eighteen():
    # D <= 108. Each linear choice below is a lower bound on the
    # contact count for this threshold. Maximize D subject to every
    # combination of choices, by solving each line separately.
    def ceiling(x,y):
        lines = [(0,0)]
        for j in range(3):
            choices = [(0,0)]
            if x >= 8+4*j:
                choices.append((1,4*(x-18-3*j)-x-y))
            if x >= 8+3*j:
                choices.append((2,4*(x-17-2*j)-72-2*x-2*y))
            lines = [(a+c,d+e) for a,d in lines for c,e in choices]
        return min([(x*(18-y)-z)//m for m,z in lines if m] + [108])
    return 44 + max(min((108+3*(x+y))//2, ceiling(x,y), ceiling(y,x))
                    for x in range(1,17) for y in range(1,17))


def audit():
    upper_rows = [0] + deficiency()
    print('deficiency ceilings', upper_rows[1:])
    assert all(s+s*s//(s-7) <= 44 for s in range(10,15))
    T = orders()
    assert all(T[b+12] - upper_rows[b] >= 76 for b in range(12,19))
    gaps = []
    for b in range(19,112):
        upper = limit(b)
        lower = max(T[b], T[b+12]-75)
        gaps.append((lower-upper, b, lower, upper))
    print('smallest gaps', sorted(gaps)[:10])
    assert min(gaps)[0] > 0
    assert all(T[b+12] - upper_rows[b] >= 77 for b in range(12,18))
    print("rank 18 without four edges and eight anchors", eighteen())
    for b in range(18,112):
        u = eighteen() if b == 18 else limit(b)
        # Independently maximize n with both path-count constraints.
        u = max(u, max(5*b+(s*b+(s-6)*(16 if s==8 else s))//(2*(s-5))
                       for s in range(8,b-3)))
        assert u < T[b] or u+76 < T[b+12]
    tighter = deficiency(extra=True)
    print("With the two rank-8 bounds", tighter)
    assert tighter[-3:] == [110,121,133]
    assert all(T[b+13]-14-tighter[b-1] > 72 for b in range(13,19))
    print('ranks',len(gaps),'tail margin', min(T[b]-8*b+12 for b in range(112,143)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization')
    audit()
