"""Intrinsic switch checks and an independent small marked test."""
from itertools import product
from shore_rectangle import build, open_rectangle
from shared_relay_loss import edge, forbidden, safe, subsets, induced, bare_rank


def remove(G, a, b):
    G[a].remove(b)
    G[b].remove(a)


def twisted(p):
    R, X, Y = build(p)
    f = (p-1)//2
    c = 2*p+1
    for a in X | Y:
        for i in range(1, f+1):
            switch = 's'+a[0]+str(i)
            bit = str(int(int(a[1:]) != i))
            remove(R, a, switch+bit)
            edge(R, a, switch+str(1-int(bit)))
    H = X | Y
    O = open_rectangle(R, X, Y, H)
    assert safe(forbidden(O), H | {'u', 'v'})
    width = min(len(O[a] & O[b]) for a in H for b in 'uv')
    assert width >= f-1 > 0
    if p == 5:
        assert bare_rank(R) == c and bare_rank(O) == c+1
        assert bare_rank(induced(O, set('uvw'))) == c-1
    for i in range(1, f+1):
        a, b = 'sx'+str(i)+'0', 'sx'+str(i)+'1'
        remove(O, 'u', a)
        remove(O, 'v', b)
        edge(O, 'v', a)
        edge(O, 'u', b)
    assert not O['x0'] & O['u']
    edge(O, 'u', 'x0')
    if p == 5:
        assert bare_rank(O) == c
    assert all(len(e) == 2 for e in forbidden(O))
    return p, width, f


def marked():
    G = {}
    for a, b in 'ua ab bv uc cd dv ug uh gh at ge ef'.split():
        edge(G, a, b)
    # g,h have pivot support.
    D = set('abcd')
    B = set(G)-set('uv')
    F = forbidden(G)
    ext = [T for T in subsets(B) if safe(F, T)]
    r = max(map(len, ext))
    base = induced(G, set())
    for i in 'uv':
        for a in D & G[i]:
            remove(base, i, a)
    fixed = forbidden(base)
    counts = [0, 0]
    for z in 'tef':
        if G[z] & base['u']:
            continue
        for bits in product('uv', repeat=len(D)):
            col = dict(zip(sorted(D), bits))
            if any(col[a] == col[b] for a in D for b in D & G[a]):
                continue
            if any(col[a] == 'u' for a in D & G[z]):
                continue
            out = induced(base, set())
            for a, i in col.items():
                edge(out, a, i)
            edge(out, 'u', z)
            actual = forbidden(out)
            assert {e for e in actual if len(e) == 3} == {e for e in F if len(e) == 3}
            rank = max(len(T) for T in subsets(out) if safe(actual, T))
            for c in (r, r+1):
                old = all(z in T for T in ext if len(T) == c-1
                          and safe(F, T | set('uv')))
                tops = all(not safe(fixed, T | {i}) or (i == 'u' and z in T)
                           or any(col[a] == i for a in D & T)
                           for T in ext if len(T) == c for i in 'uv')
                assert (old and tops) == (rank <= c)
                counts[int(rank <= c)] += 1
    assert all(counts)
    return counts


def moving_tips():
    G = {}
    for a, b in 'ua ub ab vc bc ud ve uf vf fd ug vg gh uh vh ut tw'.split():
        edge(G, a, b)
    # f has one bare pivot contact, g,h have common tips.
    F = forbidden(G)
    B = set(G)-set('uv')
    C = G['u'] & G['v']
    D = G['u'] ^ G['v']
    owner = {a: ('u' if a in G['u'] else 'v') for a in D}
    tested = 0
    for bits in product((0, 1), repeat=len(D)):
        flip = dict(zip(sorted(D), bits))
        if any(flip[a] != flip[b] for a in D for b in G[a] & D):
            continue
        if any(len({flip[a] for a in G[f] & D}) > 1 for f in C if not G[f] & C):
            continue
        out = induced(G, set())
        for a in D:
            if flip[a]:
                remove(out, a, owner[a])
                edge(out, a, 'uv'.replace(owner[a], ''))
        new = forbidden(out)
        assert {e for e in new if e <= B} == {e for e in F if e <= B}
        predicted = set()
        for item in F:
            if item <= B:
                continue
            i, = item-B
            points = item & B
            flags = {flip[a] for a in points & D}
            if not flags and len(points) == 1:
                flags = {flip[a] for a in G[next(iter(points))] & D}
            if flags == {1}:
                i = 'uv'.replace(i, '')
            predicted.add(frozenset(points | {i}))
        assert predicted == {e for e in new if not e <= B}
        tested += 1
    assert tested > 1
    return tested


if __name__ == '__main__':
    print('moving tip assignments', moving_tips())
    print('marked outputs, failing and passing', marked())
    print('width, minimum common tips, switches moved',
          [twisted(p) for p in (5, 8, 13, 32)])
