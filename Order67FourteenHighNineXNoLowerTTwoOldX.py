"""High projection for T=(10,5) with exactly two old X in the no-lower case."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product

X = tuple(range(9))
U = X[:5]
T, *Q = range(9, 14)
GEN = (T, *Q)
MARK = X[-1]
OLD_T = (5, MARK)
WEAK_X = 6
RIGHT = X[5:] + tuple(Q)
ALL = (1 << 14) - 1
XM = (1 << 9) - 1
PAIRS = tuple(combinations(range(8), 2))


def mask(nodes):
    return sum(1 << i for i in nodes)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def toggle(adj, i, j):
    adj[i] ^= 1 << j
    adj[j] ^= 1 << i


def label_options(h, x):
    active = {2: (7,), 3: (6, 7), 4: (6,), 5: (5, 6)}.get(h, ())
    return active if x else (-1,) + active


def genus_shapes():
    for subset in range(8):
        adj = [0] * 14
        for k, i in enumerate(Q[:3]):
            toggle(adj, T, i)
            if subset & 1 << k:
                toggle(adj, Q[-1], i)
        for i in OLD_T:
            toggle(adj, T, i)
        for weak in Q + [WEAK_X]:
            for extra in Q if weak == WEAK_X else [None]:
                if extra is not None:
                    toggle(adj, weak, extra)
                cols = tuple(2 - (i == weak) - bool(adj[T] & 1 << i) for i in RIGHT)
                old = [2] + [cols[RIGHT.index(i)] + (extra == i) for i in Q]
                gamma = [(adj[i] & mask(GEN)).bit_count() for i in GEN]
                h = tuple(a + b for a,b in zip(old,gamma))
                labelled = []
                for other in product(*(label_options(h[i],old[i]) for i in range(1,5))):
                    c = (5,)+other
                    types = tuple((hi+ci,ci) if ci!=-1 else None for hi,ci in zip(h,c))
                    with_c = (11,6) in types
                    if not with_c and any(t in ((9,7),(9,6)) for t in types):
                        continue
                    chosen = mask(i for i, t in zip(GEN,types)
                                  if t in ((10,7),(11,6))
                                  or (t == (10,6) and not with_c))
                    own = sum((4 if types[i-T] in ((10,7),(11,6)) else 0)+gamma[i-T]
                              for i in bits(chosen))
                    d = sum((8-ci)*x for ci,x in zip(c,old) if ci>=0)
                    weighted = sum(ci if ci>=0 else max(0,6-hi) for ci,hi in zip(c,h))
                    if own+d<=34 and 72+weighted+4*(18+d)<=265:
                        labelled.append(c)
                if labelled:
                    yield tuple(adj),cols,h,extra,tuple(labelled)
                if extra is not None:
                    toggle(adj, weak, extra)


def cuts(shape):
    fixed, target, _, extra, _ = shape
    eligible = tuple(p for p in PAIRS if all(target[i] for i in p))
    for rows in combinations_with_replacement(eligible,5):
        residual = list(target)
        for row in rows:
            for i in row:
                residual[i] -= 1
        if any(residual):
            continue
        adj = list(fixed)
        for u,row in zip(U,rows):
            for i in row:
                toggle(adj,u,RIGHT[i])
        if extra is None or not adj[WEAK_X] & adj[extra]:
            yield tuple(adj)


@cache
def forms(h,c):
    active = tuple(i for i in GEN if c[i-T]>=0)
    rows=[]
    for l in range(5):
        for gg in combinations(active,l):
            d = sum(8-c[i-T] for i in gg)
            raw = sum(h[i-T]+c[i-T]-10 for i in gg)
            if d>4 or raw<0 or (l==4 and d==4):
                continue
            if l>1 and any((h[i-T],c[i-T])==(5,5) for i in gg):
                continue
            for xx in combinations(X,6-l):
                rows.append((mask(xx+gg),d,raw))
    return tuple(rows)


ROOT = mask(U+(T,))


def has_all_options(adj,h,c):
    found=0
    for s,d,raw in forms(h,c):
        if any(adj[i]&s for i in bits(s)):
            continue
        off=ALL^s
        possible=mask(i for i in bits(off&XM&~found)
                      if not adj[i]&off and (i!=MARK or s==ROOT))
        if not possible:
            continue
        cross=tuple((adj[i]&s).bit_count() for i in bits(off))
        sig=sum(max(0,2-x) for x in cross)
        exc=sum(max(0,x-2) for x in cross)
        if d+sig<=4 and exc<=raw:
            found|=possible
            if found==XM:
                return True
    return False


def main():
    counts=Counter()
    for shape in genus_shapes():
        _,_,h,_,labels=shape
        counts['shape']+=1
        for adj in cuts(shape):
            counts['cut']+=1
            for c in labels:
                counts['label']+=1
                counts['local']+=has_all_options(adj,h,c)
    actual=tuple(counts[k] for k in ('shape','cut','label','local'))
    assert actual==(16,2247,7395,0), actual
    print(actual,flush=True)


if __name__=='__main__':
    main()
