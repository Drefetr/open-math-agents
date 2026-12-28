"""Independent finite controls for Critical.md, using only the standard library."""
from itertools import combinations


def bits(mask):
    while mask:
        i = mask & -mask
        yield i.bit_length() - 1
        mask ^= i


def link(g, u, v):
    g[u] |= 1 << v
    g[v] |= 1 << u


def independent(g, s):
    return all(not g[v] & s for v in bits(s))


def triangle_free(g):
    return all(not adj >> v & 1 and independent(g, adj) for v, adj in enumerate(g))


def profile(g):
    """Compute every induced rank by a maximum independent set recurrence."""
    rank = bytearray(1 << len(g))
    sets = []
    for s in range(1 << len(g)):
        if s:
            u = s & -s
            t = s ^ u
            rank[s] = max(rank[t], 1 + rank[t & ~g[u.bit_length()-1]])
        if rank[s] == s.bit_count():
            sets.append(s)
    return rank, sets


def critical(g, rank):
    full = (1 << len(g)) - 1
    return all(2 + rank[full & ~(g[i] | g[j])] > rank[-1]
               for i, adj in enumerate(g) for j in bits(adj) if i < j)


def augment(g, y, a, A):
    """A and B are alternative independent neighbourhoods at y. Use C4."""
    B = g[y]
    assert (1 << a) & A & ~B
    parts = (1 << a, (1 << y) | (A & ~(B | (1 << a))), g[a], B & ~g[a])
    assert sum(map(int.bit_count, parts)) == sum(
        any(p >> v & 1 for p in parts) for v in range(len(g)))
    assert all(independent(g, p) for p in parts)
    n = len(g)
    h = list(g) + [0]*4
    for i,p in enumerate(parts):
        link(h, n+i, n+(i+1)%4)
        for v in bits(p):
            link(h, n+i, v)
    return h


def expand(g, A, B):
    """Add x-v-y with endpoint neighbourhoods A,B."""
    n = len(g)
    h = list(g)+[0]*3
    link(h,n,n+1)
    link(h,n+1,n+2)
    for v in bits(A):
        link(h,n,v)
    for v in bits(B):
        link(h,n+2,v)
    return h


def check():
    tested = alternatives = clones = expansions = checked_c4 = 0
    for n in range(2,7):
        edges = list(combinations(range(n),2))
        for mask in range(1 << len(edges)):
            g = [0]*n
            for e in bits(mask):
                link(g,*edges[e])
            if not triangle_free(g):
                continue
            tested += 1
            rank,sets = profile(g)
            b = rank[-1]
            full = (1 << n)-1
            crit = critical(g,rank)
            maxima = [s for s in sets if s.bit_count() == b]
            blocked = all(any(not s & m for m in maxima) for s in sets)
            for y, B in enumerate(g):
                for A in sets:
                    if A == B or A >> y & 1 or rank[full & ~(A | (1<<y))] >= b:
                        continue
                    if not A & ~B:
                        assert not crit
                        continue
                    alternatives += 1
                    a = next(bits(A & ~B))
                    Q = (1<<y) | (A & ~(1<<a)) | (B & ~g[a])
                    assert all(Q & m for m in maxima)
                    assert not Q & (g[a] | (1<<a))
                    # Check the full output exhaustively through five input vertices.
                    if n <= 5:
                        h = augment(g,y,a,A)
                        assert triangle_free(h)
                        assert profile(h)[0][-1] <= b+1
                        checked_c4 += 1
                if crit and B:
                    h = expand(g, 1<<y, B)
                    hrank,hsets = profile(h)
                    assert triangle_free(h) and hrank[-1] == b+1 and critical(h,hrank)
                    if blocked:
                        hmax = [s for s in hsets if s.bit_count() == b+1]
                        assert all(any(not s & m for m in hmax) for s in hsets)
                    clones += 1
            if not crit:
                continue
            for A,B in combinations(sets,2):
                Q = A|B
                if not A or not B or not all(Q & m for m in maxima):
                    continue
                h = expand(g,A,B)
                hrank = profile(h)[0]
                assert triangle_free(h) and hrank[-1] == b+1
                minimal = not A & B and all(
                    any(m & Q == 1 << v for m in maxima) for v in bits(Q))
                assert critical(h,hrank) == minimal
                expansions += 1
    print('Triangle-free bases, orders 2 through 6:',tested)
    print('Alternative neighbourhoods with a new endpoint:',alternatives)
    print('C4 outputs checked directly, bases through 5:',checked_c4)
    print('Path expansions, critical bases and nonisolated roots:',clones)
    print('Two-part hitting sets checked for criticality:',expansions)
    assert tested == 6227 and alternatives and checked_c4 and clones and expansions


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
