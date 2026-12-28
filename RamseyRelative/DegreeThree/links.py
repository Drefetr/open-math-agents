"""Local tests for the common root and marked spokes. No Ramsey input."""
from collections import Counter, deque
from itertools import combinations


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask ^= x


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def independent(h,s):
    return not any(h[j]&s for j in bits(s))


def solutions(h,k,Y,D):
    """Brute-force star sets. h is kept and k is the other colour on Y."""
    for s in subsets(Y & ~D):
        if independent(h,s|D) and independent(k,Y & ~(s|D)):
            yield s|D


def conflict(h,k,Y,D):
    """A positive literal at u forces negative neighbours by h and vice versa."""
    parent = {(u,1):None for u in bits(D)}
    queue = deque(parent)
    while queue:
        a = queue.popleft()
        u,keep = a
        if not keep and (1<<u)&D:
            path = []
            while a is not None:
                path.append(a[0])
                a = parent[a]
            path.reverse()
            assert len(path)%2 == 0 and (1<<path[0])&D
            assert all((h,k)[i%2][x]>>y&1
                       for i,(x,y) in enumerate(zip(path,path[1:])))
            return path
        for x in bits((h if keep else k)[u]&Y):
            b = (x,1-keep)
            if b not in parent:
                parent[b] = a
                queue.append(b)
    return None


def signed(n,two=None):
    """All signed triangle-free graphs. With two shores enforce the root signing."""
    pairs = list(combinations(range(n),2))
    adj,red,blue = ([0]*n for _ in range(3))
    def visit(i):
        if i==len(pairs):
            yield adj,red,blue
            return
        yield from visit(i+1)
        x,y = pairs[i]
        if adj[x]&adj[y]:
            return
        adj[x] |= 1<<y
        adj[y] |= 1<<x
        for c,side in enumerate((red,blue)):
            if two is not None and ((c==0 and y<two) or (c==1 and x>=two)):
                continue
            side[x] |= 1<<y
            side[y] |= 1<<x
            yield from visit(i+1)
            side[x] ^= 1<<y
            side[y] ^= 1<<x
        adj[x] ^= 1<<y
        adj[y] ^= 1<<x
    yield from visit(0)


def strong(red,blue,m):
    full = (1<<(2*m))-1
    for v in bits(full):
        reach = 1<<v
        old = 0
        while old!=reach:
            old = reach
            for w in bits(old):
                reach |= (blue if w<m else red)[w]
        if reach != full:
            return False
    return True


def balanced():
    for m in (1,2,3):
        full = (1<<(2*m))-1
        R = (1<<m)-1
        B = full^R
        unbal = [s for s in subsets(full) if s.bit_count()!=m]
        count = Counter()
        for g,h,k in signed(2*m,m):
            count['links'] += 1
            works = lambda s: independent(h,s) and independent(k,full^s)
            rigid = not any(works(s) for s in unbal)
            bipartite = independent(g,R) and independent(g,B)
            assert rigid==(bipartite and strong(h,k,m))
            if rigid:
                assert set(filter(works,subsets(full)))=={R,B}
                count['balanced'] += 1
        print('Spokes per colour, signed links, forced balance:',m,count['links'],count['balanced'])
        assert count['balanced']==(0,2,438)[m-1]


def small():
    totals = Counter()
    # Nonisolated neighbours. Isolated pins can always be set freely.
    for n in range(2,7):
        full = (1<<n)-1
        pins = [s for s in subsets(full) if s.bit_count() in (2,3)]
        for g,h,k in signed(n):
            if not all(g):
                continue
            choices = list(solutions(h,k,full,0))
            assert choices
            totals['signed'] += 1
            bipartite = any(independent(g,s) and independent(g,full^s) for s in choices)
            common = full
            for t in choices:
                common &= ~(choices[0]^t)
            if bipartite:
                assert not common
            for D in pins:
                if not independent(g,D):
                    continue
                totals['pins'] += 1
                a = any((s&D)==D for s in choices)
                b = any(not (s&D) for s in choices)
                if not a and not b:
                    assert n==6 and bipartite and common==0
                    totals[D.bit_count()] += 1
                assert (conflict(h,k,full,D) is None)==a
                assert (conflict(k,h,full,D) is None)==b
    assert (totals[2],totals[3])==(4680,720)
    print('Orders 2–6, signed links without isolates, pin sets, mixed-only pairs and triples:',
          totals['signed'],totals['pins'],totals[2],totals[3])


def examples():
    for n,red,blue,D,mixed in [
        (6, [(0,1),(2,3),(4,5)], [(1,2),(3,4),(5,0)],9,{1,8}),
        (7, [(0,1),(1,2),(3,4),(6,0),(6,2)], [(2,3),(4,0),(5,6)],34,{32})]:
        h,k = [0]*n,[0]*n
        for a,edges in ((h,red),(k,blue)):
            for i,j in edges:
                a[i] |= 1<<j
                a[j] |= 1<<i
        g = [a|b for a,b in zip(h,k)]
        assert independent(g,D) and all(independent(g,s) for s in g)
        assert {s&D for s in solutions(h,k,(1<<n)-1,0)}==mixed
    print('Local mixed-only and individually forced examples passed')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    balanced()
    examples()
    small()
