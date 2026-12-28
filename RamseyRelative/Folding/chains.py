"""Dynamic and static fold counts. Small graph controls only."""
from functools import lru_cache
from itertools import combinations
from fold import alpha, fold, graph, induced, labelled, simple_tf, vertices
from blocker import blocked, independent


def cycles(h):
    out = set()

    def paths(root, v, used):
        if h[v] >> root & 1 and used.bit_count() >= 3:
            out.add(used)
        for u in vertices(h[v] & ~used):
            if u > root:
                paths(root, u, used | (1 << u))
    for v in range(len(h)):
        paths(v, v, 1 << v)
    return out


def two(h):
    return sum(1 << v for v, row in enumerate(h) if row.bit_count() == 2)


def critical(h):
    a = alpha(h)
    for x,row in enumerate(h):
        for y in vertices(row):
            if x < y:
                g = list(h)
                g[x] ^= 1 << y
                g[y] ^= 1 << x
                if alpha(tuple(g)) != a + 1:
                    return False
    return True


@lru_cache(None)
def depths(h):
    choices = [fold(h,v) for v in vertices(two(h))]
    return {k+1 for g in choices if simple_tf(g) for k in depths(g)} or {0}


def static(h, core):
    """Compare all-order legality directly with the cycle inequalities."""
    cs = cycles(h)
    count = best = 0

    @lru_cache(None)
    def possibilities(g,t):
        if not t:
            return frozenset([True])
        outcomes = set()
        for v in vertices(t):
            if g[v].bit_count() != 2:
                outcomes.add(False)
                continue
            r = fold(g,v)
            if not simple_tf(r):
                outcomes.add(False)
                continue
            old = [i for i in range(len(g)) if i != v and not g[v] >> i & 1]
            rem = sum(1<<j for j,i in enumerate(old) if t>>i & 1)
            assert rem.bit_count()+1 == t.bit_count()
            outcomes.update(possibilities(r,rem))
        return frozenset(outcomes)

    t = two(h)
    s = t
    while s:
        if independent(h,s):
            count += 1
            odd = all(c.bit_count()-2*(s&c).bit_count() >= 5
                      for c in cs if c.bit_count()%2)
            forest = all(c.bit_count() > 2*(s&c).bit_count()
                         for c in cs if not c.bit_count()%2)
            if core:
                assert forest
            assert possibilities(h,s) == {odd and forest}
            if odd and forest:
                best = max(best,s.bit_count())
        s = (s-1)&t
    assert best <= max(depths(h))
    if core:
        assert best == max(depths(h))
        miss = blocked(h) is not None
        for v in vertices(t):
            r = fold(h,v)
            if not simple_tf(r):
                continue
            assert critical(r)
            if miss:
                assert blocked(r) is not None
                x,y = vertices(h[v])
                for a in vertices(h[x] & ~(1<<v)):
                    for b in vertices(h[y] & ~(1<<v)):
                        assert any(h[p] & h[b] & ~(1<<y)
                                   for p in vertices(h[a] & ~(1<<x)))
    return count


def edges_split(chosen):
    es = [e for e in combinations(range(4),2) if e not in chosen]
    for i,(x,y) in enumerate(chosen):
        a = 4+2*i
        es.extend([(x,a),(a,a+1),(a+1,y)])
    return graph(4+2*len(chosen),es)


def controls():
    graphs = packings = cores = 0
    for n in range(1,7):
        for h in labelled(n):
            graphs += 1
            core = critical(h)
            cores += core
            packings += static(h,core)
    print('Labelled graphs, critical graphs, independent nonempty packs:',
          graphs,cores,packings)
    for n in range(5,14,2):
        h = graph(n, [(i,(i+1)%n) for i in range(n)])
        assert critical(h) and depths(h) == {(n-5)//2}
        static(h,True)
    print('Odd cycle depths, lengths 5 through 13:',list(range(5)))
    h = edges_split([(0,1),(0,2),(1,2),(2,3)])
    assert simple_tf(h) and critical(h) and alpha(h) == 5 and blocked(h) is None
    static(h,True)
    assert depths(h) == {1,2}
    assert depths(fold(h,10))=={0} and depths(fold(h,6))=={1}
    print('Critical 12-vertex graph, stopping depths:',sorted(depths(h)))
    h = edges_split([(0,1),(1,2),(2,3)])
    assert critical(h) and blocked(h) is not None and depths(h)=={1}
    static(h,True)
    print('Blocked critical 10-vertex example, depth one: pass')
    h = edges_split([(0,1),(0,2),(1,2)])
    assert critical(h) and depths(h)=={0} and alpha(h)==4
    rem = ((1<<len(h))-1) ^ (h[4] | (1<<4))
    middle = induced(h,rem)
    r = fold(middle,list(vertices(rem)).index(7))
    assert simple_tf(r) and len(r)==5 and alpha(r)==2
    print('Removing one closed neighbourhood unlocks a fold: pass')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    controls()
