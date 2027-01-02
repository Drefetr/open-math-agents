"""Finite checks for ActiveTipPrices. No order search."""
from itertools import combinations, product
from math import log2
from ordered_options import V, E, F, safe, subsets


def phi(h, d):
    if h == 0:
        return 0
    return max(0, h-d, h*(h-d)/(2*d), h*h*log2(h/(4*d))/(16*d))


def edges(u, graph):
    return [e for e in graph if e <= u]


def alpha(u, graph):
    return max(len(a) for a in subsets(u) if safe(a, graph))


def checks():
    bare = [e for e in F if len(e) == 2]
    triangles = [t for t in F if len(t) == 3]
    total = 0
    for u in subsets(V):
        if not safe(u, triangles):
            continue
        for t in subsets(V-u):
            if not safe(t, F):
                continue
            p = {x for x in u if safe(t | {x}, F)}
            marked = [e for e in edges(p, E) if any(e | {v} in triangles for v in t)]
            live = edges(p, bare) + marked
            for a in subsets(u):
                assert safe(t | a, F) == (a <= p and safe(a, live))
            d = alpha(p, live)
            for x in subsets(p):
                assert len(edges(x, live)) >= phi(len(x), d)
            for price in (0, 1, 3):
                # Relax M(d) to |U| when d>0.
                threshold = min(price*(len(u)-h)+max(0, phi(h, d)-len(edges(u, bare)))
                                for h in range((len(u) if d else 0)+1))
                score = price*len(u-p)+len(marked)
                bill = 0
                for f in F:
                    if len(f & u) == 1:
                        bill += price*len(f & t)/len(f-u)
                    if len(f & u) == 2 and len(f & t) == 1:
                        bill += 1
                assert threshold <= score <= bill
            total += 1
    return total


def cycle(n):
    return [{i, (i+1) % n} for i in range(n)]


def family(n, q):
    # One mask per class records exactly which bundles have a selected tip.
    # A nonempty bundle can always be filled to its full multiplicity.
    f, h = cycle(n), cycle(q)
    base, index = set(range(n)), set(range(q))
    s, t = alpha(base, f), alpha(index, h)
    copies = q*n+1
    assert all(len(edges(a, f)) < 3 for a in subsets(base) if len(a) == 3)
    assert all(len(edges(a, h)) < 3 for a in subsets(index) if len(a) == 3)
    assert all(sum(v in e for e in h)*len(f)*copies > q*n for v in index)
    blocks = [(len(mask)*copies, alpha(base, [f[i] for i in mask]))
              for mask in subsets(set(range(len(f)))) if mask]
    # Enumerate the compatible hit classes, optimizing each copy separately.
    worst = q*n
    cap = residual = 0
    for hit in subsets(index):
        if not safe(hit, h):
            continue
        free = (q-len(hit))*n
        worst = min(worst, free+len(hit)*min(v for _, v in blocks))
        cap = max(cap, free+len(hit)*max(b+v for b, v in blocks))
        residual = max(residual, len(hit)*max(b for b, _ in blocks))
    assert worst == cap-residual == q*n-t*(n-s)
    # A fixed return within budget cannot take a tip or both ends of an edge.
    assert copies > q*n
    assert q*s < worst


if __name__ == "__main__":
    print("Activation, edge prices and scores:", checks())
    for n, q in product((4, 5, 7), repeat=2):
        family(n, q)
    print("All nine compressed family checks passed.")
