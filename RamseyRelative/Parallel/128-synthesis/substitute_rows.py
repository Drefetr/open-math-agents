"""Small support-sensitive regressions for SubstituteRows."""
from itertools import combinations


def edge(a, b):
    return frozenset((a, b))


def forbidden(v, e):
    tri = {frozenset(t) for t in combinations(v, 3)
           if all(edge(*p) in e for p in combinations(t, 2))}
    assert not any(all(edge(*p) in e for p in combinations(t, 2))
                   for t in combinations(v, 4))
    return tri | {p for p in e if not any(p <= t for t in tri)}


def safe(s, fs):
    return all(not f <= s for f in fs)


def selections(v, fs):
    if not v:
        yield set()
        return
    x = next(iter(v))
    for s in selections(v - {x}, fs):
        yield s
        if safe(s | {x}, fs):
            yield s | {x}


def run(t, deleted):
    piv = {f'x{i}' for i in range(t)}
    rows = [{f'y{i}', f'p{i}', f'q{i}'} for i in range(t)]
    old = set('abz') | piv | set().union(*rows) | {f'r{i}' for i in range(t)}
    e = {edge(*p) for p in combinations('abz', 2)}
    for i in range(t):
        e.update(edge(f'x{i}', v) for v in ('a', 'b', f'y{i}'))
        e.update(edge(*p) for p in combinations([f'{v}{i}' for v in 'pqr'], 2))
        e.add(edge('a', f'r{i}'))
    assert len({frozenset(y for y in old if edge(x, y) in e) for x in old}) == len(old)
    fs = forbidden(old, e)
    w = old - piv
    fw = {f for f in fs if f <= w}
    tests = [r - {f'y{i}'} for i, r in enumerate(rows)]
    union = set().union(*tests)
    assert all(not safe(set('ab') | (b - union), fw) for b in fw if b & union)
    assert all(safe(s | union, fw) for s in selections(w, fw) if set('ab') <= s)
    # C5 with two nonadjacent anchors, plus disjoint anchored edges.
    req = {'L': {0}, 'R': {1}, 'M': {0, 1}}
    req.update({f'S{i}': {i} for i in range(2, t)})
    sites = set(req)
    out = (w - deleted) | sites
    new = {p for p in e if p <= out} | {edge('L', 'R')}
    for x, js in req.items():
        new.update(edge(x, y) for j in js for y in rows[j] - deleted)
    fo = forbidden(out, new)
    assert edge('L', 'R') in fo and safe(set('abM'), fo)
    assert not any(safe(set('ab') | {x}, fs) for x in piv)
    best = max(map(len, selections(old, fs)))
    used = set()
    for s in selections(out, fo):
        i = s & sites
        a = set().union(*(req[x] for x in i))
        assert len(a) >= len(i)
        exterior = s - sites
        assert safe(exterior, fs)
        returned = exterior | {f'x{j}' for j in a}
        if not safe(returned, fs):
            assert set('ab') <= exterior
            missing = [min(tests[j] - exterior, key=lambda x: x not in deleted) for j in a]
            used.update(missing)
            returned = exterior | set(missing)
        assert safe(returned, fs) and len(s) <= len(returned) <= best
    assert deleted <= used


if __name__ == '__main__':
    run(2, set())
    run(2, {'p0'})
    run(3, {'q1'})
    print('SubstituteRows checks passed')
