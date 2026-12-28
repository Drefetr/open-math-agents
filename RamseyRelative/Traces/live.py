"""Integer checks for Live.md. No search library or external graph data."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from glue import alpha, edge, graph, simple_tf, vertices


def independent(h, m):
    return all(not h[x] & m for x in vertices(m))


def extremum(h):
    @lru_cache(None)
    def f(s):
        if not s:
            return 0
        i = max(vertices(s), key=lambda j: (s & h[j]).bit_count())
        r = s ^ (1 << i)
        a = f(r & ~h[i]) | (1 << i)
        b = f(r)
        return max(a, b, key=int.bit_count)
    m = f((1 << len(h)) - 1)
    assert independent(h, m)
    return list(vertices(m))


def match_glue(h, j):
    a = extremum(h)
    b = extremum(j)
    n = len(h)
    offset = n + len(j)
    k = min(len(a), len(b))
    out = list(h) + [r << n for r in j] + [0]*k
    for i, (x, y) in enumerate(zip(a, b)):
        edge(out, x, n+y)
        for z in vertices(h[x] | (j[y] << n)):
            edge(out, offset+i, z)
    assert simple_tf(out)
    assert len(out) == offset + k
    return tuple(out)


def induced(h, mask):
    v = list(vertices(mask))
    return tuple(sum(1 << j for j, y in enumerate(v) if h[x] >> y & 1)
                 for x in v)


def profiles(h):
    """For each exact alpha, maximum order of a restriction."""
    d = bytearray(1 << len(h))
    out = [0]*(len(h)+1)
    for s in range(1, 1 << len(h)):
        x = s & -s
        t = s ^ x
        d[s] = max(d[t], 1 + d[t & ~h[x.bit_length()-1]])
        out[d[s]] = max(out[d[s]], s.bit_count())
    return out


def pooled(cap, *tables):
    a = [0]
    for c in range(1, cap+1):
        seed = max(p[x]+2*(c-x) for p in tables
                   for x in range(min(c+1, len(p))))
        # Also allow padding of any already constructed graph.
        a.append(max([seed, a[-1]+2] +
                     [a[i]+a[c-i]+i for i in range(1, c//2 + 1)]))
    return a


def host_control():
    """A two-side control. No claim of liveness on this small host."""
    # Two circulants on overlapping supports plus a matching.
    perm = [0, 2, 4, 10, 12, 16, 9, 19, 15, 6, 20, 14, 5]
    r = graph(21, [(perm[i], perm[(i+d)%13]) for i in range(13) for d in (1,5)]
              + [(1,8), (3,7), (11,18), (13,17)])
    b = graph(21, ((i, (i+d)%21) for i in range(21) for d in (1,3,8)))
    assert all(not (x & y) for x,y in zip(r,b))
    g = list(x | y for x,y in zip(r,b)) + [0]*3
    edge(g, 1, 23)
    edge(g, 2, 23)
    assert all(not (g[x] & g[y] & g[z]) for x in range(len(g))
               for y in vertices(g[x]) for z in vertices(g[x] & g[y]))
    bare = graph(len(g), ((x,y) for x in range(len(g)) for y in vertices(g[x])
                          if x < y and not g[x] & g[y]))
    assert not any(bare[21:])
    # The old side traces are unchanged on deleting the two isolated vertices.
    red, blue = [tuple(x | y for x,y in zip(h,bare)) for h in (r,b)]
    assert simple_tf(red) and simple_tf(blue)
    assert all(x & y == z for x,y,z in zip(red,blue,bare))

    def safe_max(t, s=0):
        # Enumerate subsets omitting isolated vertices 21,22. Reject any
        # addition with a bare edge or a triangle into the selected subset.
        best = s.bit_count()
        while t and s.bit_count()+t.bit_count() > best:
            i = t & -t
            t ^= i
            x = i.bit_length()-1
            if not bare[x] & s and independent(g, g[x] & s):
                best = max(best, safe_max(t, s | i))
        return best

    assert safe_max(((1 << 21)-1) | (1 << 23)) + 2 == 14
    pr, pb = profiles(red), profiles(blue)
    values = (pooled(14, pr)[-1], pooled(14, pb)[-1], pooled(14, pr, pb)[-1])
    assert values == (56, 55, 57)
    core = induced(red, sum(1 << x for x in perm))
    assert alpha(core) == 4 and alpha(blue) == 6
    two = match_glue(core, core)
    assert len(two) == 30 and alpha(two) == 8
    out = match_glue(two, blue)
    assert len(out) == 57 and alpha(out) == 14
    print('Actual cap 14, order 24, deletion of vertex 23 (colourable control)')
    print('Maximum orders by exact alpha, before adding isolates:', pr[:9], pb[:7])
    print('Red, blue, joint pool:', values, 'constructed order/alpha:', len(out), 14)


def controls():
    @lru_cache(None)
    def cost(t):
        if t < 2:
            return 0
        a = t//2
        return cost(a)+cost(t-a)+a
    total = 0
    for t in range(1, 4097):
        assert cost(t) == total
        assert t == 1 or 2*total >= t
        total += t.bit_count()
    print('Balanced merge identity checked for 1 through 4096 layers')
    examples = []
    for n in range(1, 5):
        pairs = list(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            h = graph(n, (pairs[i] for i in vertices(mask)))
            if simple_tf(h):
                examples.append(h)
    for i,h in enumerate(examples):
        for j in examples[i:]:
            out = match_glue(h,j)
            assert alpha(out) == alpha(h)+alpha(j)
    print('Small matching merges checked:', len(examples)*(len(examples)+1)//2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    controls()
    host_control()
