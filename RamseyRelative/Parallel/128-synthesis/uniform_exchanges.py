"""Finite tests of UniformExchanges.md with integer-scaled weights."""
from collections import Counter
from cut_rewiring import conflicts, edge, powers
from adaptive_exchanges import control

stats = Counter()


def check(s, o, g, t, removed, h, r):
    b, x = s-removed, o-t
    bad = conflicts(s | o, g)
    safe = lambda z: not any(e <= z for e in bad)
    assert safe(s) and safe(t)
    assert max(len(u) for u in powers(s | o) if safe(u)) == len(s)
    assert all(len(e & s) == 2 for e in bad if e & s and e & o)
    nbr = lambda u: {i for i in s | o if any(edge(i, j) in g for j in u)}
    assert r*max((len(nbr({v}) & (s | t)) for v in x), default=0) <= h
    links = {i: {e-{i} for e in bad if i in e and len(e & s) == 2} for i in o}

    def edges(base, owners):
        return {e for i in owners for e in links[i] if e <= base}

    def covers(base, owners):
        es = edges(base, owners)
        return [f for f in powers(base) if all(e & f for e in es)]

    scale = 2*h+2
    wt = lambda u: scale*len(u)-len(t & u)-(h+1)*len(x & u)
    opt = max((u for u in powers(b | o) if safe(u)), key=wt)
    a, p, i = opt & b, opt & t, opt & x
    tp, xp = t-p-nbr(i), x-opt-nbr(p | i)
    assert len(p)+(h+1)*len(i) <= scale*len(removed)
    for y in powers(t-p):
        for z in powers(x-i):
            if not safe(y | z):
                continue
            bill = min(wt(delset) for delset in powers(p | i)
                       if safe((p | i)-delset | y | z))
            price = min(map(len, covers(a, y | z)))
            assert price*scale+bill >= wt(y | z)
            stats['joint'] += 1
            stats['paid'] += bill > 0
            if y <= tp and z <= xp and len(y) <= h:
                assert bill == 0 and price >= len(y)+(len(z)+1)//2

    def walk(v, remaining, live, used):
        es = edges(remaining, {v})
        assert es
        moved = False
        for group in powers(live):
            if not 1 <= len(group) <= r or not safe(used | group | {v}):
                continue
            for f in covers(remaining, group):
                if len(f) <= len(group) and any(f & e for e in es):
                    assert len(f) == len(group)
                    moved = True
                    stats['moves'] += 1
                    walk(v, remaining-f, live-group, used | group)
        if not moved:
            stats['terminal'] += 1
            for point in set().union(*es):
                for group in powers(live):
                    if 1 <= len(group) <= r and safe(used | group | {v}):
                        assert min(map(len, covers(remaining-{point}, group))) >= len(group)
                        stats['endpoint'] += 1

    for v in xp:
        walk(v, a, tp, frozenset())

    def families(live, marks):
        assert all(edges(a-marks, {v}) for v in xp)
        stats['families'] += 1
        for group in powers(live):
            if 1 <= len(group) <= r:
                for f in covers(a, group):
                    if len(f) == len(group):
                        add = {j for j in f if group <= nbr({j})}
                        families(live-group, marks | add)
    families(tp, set())
    return opt


def shared(q):
    s = set(range(2*q+2))
    t = len(s)
    o = set(range(t, t+q+1))
    g = {edge(0, 1), edge(0, t), edge(1, t)}
    for j in range(1, q+1):
        a, b, v = 2*j, 2*j+1, t+j
        g.update([edge(0, a), edge(a, b), edge(t, a), edge(a, v), edge(b, v)])
    assert check(s, o, g, {t}, {0}, 8, 2) == s-{0} | {t}


if __name__ == '__main__':
    shared(3)
    for removed in [set(), {0}, {2, 3}]:
        check(*control(), {8, 9, 10, 11}, removed, 8, 2)
    # Add a private triangle with a freely switchable centre. The outsider
    # can cover its new edge at zero cost before reaching the old obstruction.
    s, o, g = control()
    g.update([edge(13, 14), edge(13, 15), edge(14, 15), edge(12, 13), edge(12, 14)])
    check(s | {13, 14}, o | {15}, g, {8, 9, 10, 11, 15}, set(), 12, 2)
    assert all(stats[name] for name in ('joint', 'paid', 'moves', 'terminal', 'endpoint', 'families'))
    print(stats)
