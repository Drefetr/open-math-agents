"""Exact small checks for MarkedChords.md."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, safe


def marked(v, e):
    return e - conflicts(v, e)


def legal(v, e, f):
    return (not any(all(edge(x, y) in e | f for x, y in combinations(s, 2))
                    for s in combinations(v, 4))
            and not (marked(v, e | f) - f - marked(v, e)))


def ring(doubled):
    v = set(range(8 + doubled))
    e = {edge(j, (j+1) % 4) for j in range(4)}
    e |= {edge(4+j, (j+l) % 4) for j in range(4) for l in range(2)}
    e |= {edge(4, 6), edge(5, 7)}
    if doubled:
        e |= {edge(8, j) for j in v if edge(2, j) in e}
    return v, e


def control():
    v, e = ring(True)
    assert legal(v, e, set())
    assert all(edge(x, y) in e or any(edge(x, z) in e and edge(y, z) in e for z in v)
               for x, y in combinations(v, 2))
    choices = safe(v, e)
    assert max(map(len, choices)) == 6
    tops = {s for s in choices if len(s) == 6}
    assert tops == {frozenset(map(int, x)) for x in ('012678', '023458', '123478')}
    f = {edge(0, 2)}
    assert legal(v, e, f)
    assert marked(v, e | f) == marked(v, e) | f
    assert {s for s in safe(v, e | f) if len(s) == 6} == {frozenset({1, 2, 3, 4, 7, 8})}
    row = {edge(9, 4), edge(9, 3)}
    assert legal(v | {9}, e | f, row)
    assert max(map(len, safe(v | {9}, e | row))) == 7
    assert max(map(len, safe(v | {9}, e | f | row))) == 6
    # Opposite square diagonals are separately legal but conflict.
    assert legal(v, e, {edge(1, 3)}) and not legal(v, e, f | {edge(1, 3)})
    print('Diameter-two control and opposing diagonals passed')


def stars(v, e):
    m = marked(v, e)
    old = safe(v, e)
    cap = max(map(len, old))
    count = 0
    for i in v:
        link = {x for x in v if edge(i, x) in e}
        bare = {x for x in link if edge(i, x) not in m}
        for a in powers(v - link - {i}):
            f = {edge(i, x) for x in a}
            inside = {p for p in e if p <= link | a}
            seen = set().union(*inside)
            test = (inside <= m and not bare & seen
                    and not any(len(p) == 3 for p in conflicts(link | a, inside)))
            assert test == legal(v, e, f)
            if not test:
                continue
            assert len(marked(v, e | f)) == len(m) + len(seen & a)
            new = set(safe(v, e | f))
            for t in old:
                if len(t) == cap and i in t:
                    hit = bool(t & (a - seen)) or any(p <= t and p & a for p in inside)
                    assert (t not in new) == hit
            count += 1
    return count


def matching_rule():
    v, e = ring(True)
    # Separately legal marked insertions on two independent copies.
    v |= {x + 10 for x in v}
    e |= {frozenset(x + 10 for x in p) for p in e}
    choices = [edge(0, 2), edge(0, 8), edge(1, 3)]
    choices += [frozenset(x+10 for x in p) for p in choices]
    checked = 0
    for f in powers(choices):
        if len(set().union(*f)) < 2*len(f):
            continue
        compatible = not any(all(edge(a, b) in e for a in p for b in q)
                             for p, q in combinations(f, 2))
        assert compatible == legal(v, e, set(f))
        if compatible:
            assert marked(v, e | f) == marked(v, e) | f
        checked += 1
    print('Matching tests', checked)


if __name__ == '__main__':
    control()
    matching_rule()
    print('Legal stars checked', sum(stars(*ring(t)) for t in (False, True)))
