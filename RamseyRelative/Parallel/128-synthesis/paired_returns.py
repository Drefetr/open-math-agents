"""Finite checks for PairedReturns, using integer objective weights."""
from itertools import product
from random import Random
from record_splits import conflicts, e, rank, safe, subsets

rng = Random(151)


def check(t, s0, f, cap, g):
    lo, hi = (cap-1)//3, 2*cap//3+1
    high = [x for x in f if len(x & t) >= hi]
    low = [x for x in f if len(x & t) <= lo]
    assert all(x in high or x in low for x in f if len(x) >= cap-g)
    assert s0 in low and 16*(cap-len(s0)) <= g
    scale = 2*cap
    a, b = max(product(high, low), key=lambda p:
               scale*(len(p[0])+len(p[1]))+g*len(p[0] & p[1]))
    common = a & b
    for u, v in product(f, repeat=2):
        # Two layers of multiplicity, including points outside a | b.
        d = len((a | b)-(u | v)) + len(common-(u & v))
        extra = d+len(u)+len(v)-len(a)-len(b)
        losses = len(common-u)+len(common-v)
        if d*32 <= g:
            assert (u in high and v in low) or (v in high and u in low)
        if u in high and v in low:
            wrong = len(u & (b-a))+len(v & (a-b))
            assert scale*extra+g*wrong <= scale*d+g*losses
    return a, b


def triangles():
    # Left edge. Every right point tips it. All other crossing
    # edges are bare. The left shore and right plus one end are tops.
    c = 12
    x, y = set(range(c)), set(range(c, 2*c-1))
    edges = {e(i, j) for i in x for j in y} | {e(0, 1)}
    bad = conflicts(x | y, edges)
    assert rank(x | y, bad) == c
    tops = [x, y | {0}, y | {1}]
    assert all(safe(a, bad) for a in tops)
    # All other safe sets are subsets of these by the bare cross edges.
    sample = [a-z for a in tops for z in subsets(range(3))]
    sample += [set(rng.sample(sorted(rng.choice(tops)), rng.randrange(c+1)))
               for _ in range(90)]
    a, b = check(x, tops[1], sample, c, 1)
    assert len(a & b) == 1
    l, r = a-b, b-a
    # Delete the common point and all triangles disappear. Its other
    # endpoint becomes isolated even though no exclusive point was spent.
    def project(z):
        return {e(next(iter(q & l)), next(iter(q & r)))
                for q in bad if not q & z}
    assert len(project(set())) == len(l)*len(r)
    assert len(project(a & b)) == (len(l)-1)*len(r)
    print("triangle bank pairs", len(sample)**2)


def large():
    # Safe subfamilies in a complete bipartite graph with extra isolated
    # vertices (in both maxima). Nonzero shared and exclusive loss budgets.
    c, g = 1536, 128
    t, s = set(range(c)), set(range(c-240, 2*c-240))
    f = [t, s]
    for _ in range(180):
        a = rng.choice([t, s])
        f.append(a-set(rng.sample(sorted(a), rng.randrange(10))))
    check(t, s, f, c, g)
    print("large bank pairs", len(f)**2)


def objective():
    # Abstract safe families, including instances where the best pair
    # strictly improves on the starting combined weight via shared points.
    c, g = 768, 64
    t, s = set(range(c)), set(range(c, 2*c))
    a = t-set(range(160)) | set(range(c, c+159))
    b = s-set(range(c+400, c+561)) | set(range(160, 320))
    f = [t, s, a, b]
    for _ in range(70):
        p = rng.choice([a, b, t, s])
        f.append(p-set(rng.sample(sorted(p), rng.randrange(8))))
    assert check(t, s, f, c, g) == (a, b)
    print("abstract pairs", len(f)**2)


if __name__ == "__main__":
    triangles()
    large()
    objective()
