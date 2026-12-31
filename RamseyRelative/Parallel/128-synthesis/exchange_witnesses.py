"""Small direct checks for ExchangeWitnesses.md."""
from itertools import combinations, product
from math import comb
from random import Random
from cut_rewiring import conflicts, edge, powers, safe


def matching_size(labels, graph):
    owner = {}

    def augment(a, seen):
        for w in graph[a]:
            if w in seen:
                continue
            seen.add(w)
            if w not in owner or augment(owner[w], seen):
                owner[w] = a
                return True
        return False

    for a in labels:
        augment(a, set())
    return len(owner)


def inspect(a, p, s, g, counts):
    labels = a | p
    assert not any(e <= labels for e in g)
    # Vertices outside labels and S may be actual tips.
    v = set().union(*g, labels, s)
    bad = conflicts(v, g)
    assert not any(e <= s for e in bad)
    records = [(next(iter(e & labels)), e-labels) for e in bad if e <= s|labels]
    assert all(d and len(d) <= 2 for _,d in records)

    def cost(w, j):
        return min(len(y) for y in powers(w)
                   if all(y & d for x,d in records if x in j and d <= w))

    data = {}
    for w in powers(s):
        active = {x for x,d in records if d <= w} & a
        f = cost(w,labels)
        optional = min(len(labels-j)+cost(w,j) for j in powers(labels))
        valid = [q for q in powers(w|labels) if not any(e <= q for e in bad)]
        assert len(w|labels)-max(map(len,valid)) == optional
        assert len(w|labels)-max(len(q) for q in valid if labels <= q) == f
        data[w] = (active, f, optional)
        counts[0] += 1
        counts[1] += f != optional
    for r in range(1,len(p)+1):
        delta = len(p)-r+1
        for kind in (1,2):
            hits = {w for w,z in data.items() if z[kind] >= len(z[0])+delta}
            for w in hits:
                if any(u < w for u in hits):
                    continue
                b = data[w][0]
                t = len(b)+delta
                counts[1+kind] += 1
                assert data[w][kind] == t
                assert all(data[w-{x}][kind] == t-1 and data[w-{x}][0] == b for x in w)
                assert all(cost(w,k) > len(k) for k in powers(b) if k)
                if kind == 1:
                    singles = set().union(*(d for _,d in records if d <= w and len(d)==1))
                    assert len(w) <= 2*t-len(singles)
                    continue
                assert len(w) <= 2*comb(t+2,3)
                active_rows = [(x,d) for x,d in records if d <= w]
                essential = set()
                for choices in product(*(d for _,d in active_rows)):
                    graph = {x:set() for x in b|p}
                    for (x,_), y in zip(active_rows,choices):
                        graph[x].add(y)
                    size = matching_size(list(b)+list(p),graph)
                    assert size >= t and matching_size(b,graph) == len(b)
                    counts[4] += 1
                    if size != t:
                        continue
                    for x in w:
                        smaller = {i:row-{x} for i,row in graph.items()}
                        if matching_size(b|p,smaller) == t-1:
                            essential.add(x)
                            tight = [k for k in powers(b|p)
                                     if len(k)-len(set().union(*(smaller[i] for i in k))) == r]
                            assert tight and all(len(k & p) >= r for k in tight)
                assert essential == w
    return data[frozenset(s)]


def check_common_selection(rng):
    # Use actual maxima before and after a deletion; no first-failure
    # assumption is needed once the equal ranks and the selected K are given.
    v = set(range(7))
    pools = drops = families = 0
    for _ in range(70):
        g = {edge(x,y) for x,y in combinations(v,2) if rng.random() < .42}
        if any(sum(e <= set(q) for e in g) == 6 for q in combinations(v,4)):
            continue
        bad = conflicts(v,g)
        cap = max(map(len, safe(v,g)))
        for p in v:
            if not any(p in e and len(e)==3 for e in bad):
                continue
            rem = v-{p}
            hs = set(safe(rem,{e for e in g if e <= rem}))
            top = next((t for t in hs if len(t)==cap),None)
            if top is None:
                continue
            families += 1
            k = frozenset([min(top)])
            union = set(k)
            absent = set()
            for a in powers({x for x in rem if edge(x,p) not in g}):
                if any(e <= a for e in g):
                    continue
                pools += 1
                labels = a | {p}
                records = [(next(iter(e & labels)),e-labels) for e in bad
                           if len(e & labels)==1 and k | (e-labels) in hs]
                left = records[:]
                for x in k & a:
                    left = [(i,d) for i,d in left if not any(j==x and f<=d for j,f in left)]
                while True:
                    banned = []
                    for x in a:
                        row = [d for i,d in left if i==x]
                        if not any(not d & f for d,f in combinations(row,2)):
                            banned.extend(row)
                    new = [(i,d) for i,d in left if not any(f<=d for f in banned)]
                    if new == left:
                        break
                    left = new
                drops += len(records)-len(left)
                assert any(i==p for i,d in left)
                for w in powers(top-a):
                    active = [(i,d) for i,d in records if d<=w]
                    b = {i for i,d in active} & a
                    if all(any(not d & y for i,d in active) for y in powers(w) if len(y)<=len(b)):
                        assert all(record in left for record in active)
                        absent |= b
                        union |= w
                        break
                else:
                    raise AssertionError('missing witness')
            assert not absent & union and frozenset(union) in hs
    assert families and drops
    print('Common selections, pools, eliminated records:',families,pools,drops)


def main():
    counts = [0]*5
    rng = Random(151)
    for _ in range(110):
        labels = set(range(3))
        s = set(range(3,7))
        g = set()
        for x,y in combinations(range(8),2):
            if {x,y} <= labels or rng.random() > .43:
                continue
            g.add(edge(x,y))
        if any(sum(e <= set(q) for e in g)==6 for q in combinations(range(8),4)):
            continue
        s = rng.choice([t for t in safe(set(range(8)),g) if t <= s and len(t)>=2])
        p = set(range(rng.randrange(1,4)))
        inspect(labels-p,p,s,g,counts)
    # A matching with full joint ownership realises the linear bound.
    for m in (2,3):
        a, p, s = {0,1}, {2}, set(range(3,3+2*m))
        g = {edge(x,y) for x,y in product(a|p,s)} | {edge(3+2*i,4+2*i) for i in range(m)}
        assert inspect(a,p,s,g,counts) == (a,m,m)
    g = {edge(2,3),edge(4,5)} | {edge(x,y) for x,y in product([0,6],range(2,6))}
    assert inspect(set(), {0,1}, set(range(2,6)), g, counts) == (set(),2,1)
    check_common_selection(rng)
    assert all(counts)
    print('Selections, distinct prices, forced cores, optional cores, projections:', counts)


if __name__ == '__main__':
    main()
