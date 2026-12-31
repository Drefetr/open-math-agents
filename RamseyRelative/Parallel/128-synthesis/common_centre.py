"""Checks for CommonCentre.md. Run with assertions enabled."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers
from shore_copies import neighbours


def paths():
    old = set("xyuv")
    sites = set("abcd")
    g = {edge("x", "y"), edge("u", "v")}
    q = {edge("a", "b"), edge("c", "d")}
    names = dict(a="y", b="y", c="v", d="v")
    live = {}
    for i, j in product("ab", "cd"):
        bad = conflicts(old | sites, g | q | {edge(i, "x"), edge(j, "u")})
        live[i, j] = {frozenset(t) for t in combinations(old | sites, 4)
                      if not any(b <= set(t) for b in bad)}
    centre = min(live, key=lambda w: len(live[w]))
    events = live[centre]
    checked = 0
    for e in events:
        attacks = {i for i in e & sites if neighbours(g, names[i]) & e}
        born = Counter()
        for sub in powers(attacks):
            if not sub:
                continue
            move = tuple(next(iter(sub & set(pair)), owner)
                         for pair, owner in zip(("ab", "cd"), centre))
            after = live[move]
            killed = {t for t in events if any(
                i in t and neighbours(g, names[i]) & t for i in sub)}
            assert e in killed and killed <= events-after
            assert len(after-events) >= len(events-after)
            if len(sub) == 1:
                born.update(after-events)
            if len(sub) == 2:
                checked += 1
        assert max(born.values(), default=0) <= 1
    assert checked
    print("Centred live events, two-site batches:", len(events), checked)


def double_birth():
    # Two targets i,k each take a different contact from the rival j.
    v = set("xyvuwstz")
    g = {edge(*p) for p in ("xy", "vx", "vy", "ux", "wy", "vs", "vt", "xs", "yt")}
    q = {edge(*p) for p in ("ij", "kj", "js", "jt")}
    # Pad both events to cap+1 with empty rows labelled by z.
    cap = 1 + max(len(t) for t in powers(v) if not any(p <= t for p in conflicts(v, g)))
    dummy = set(range(cap-3))
    e, f = set("xyik") | dummy, set("xyzj") | dummy
    def holds(a, b):
        bad = conflicts(v | set("ijk") | dummy, g | q | {edge("x", a), edge("y", b)})
        return tuple(not any(p <= t for p in bad) for t in (e, f))
    assert holds("j", "j") == (True, False)
    assert holds("i", "j") == holds("j", "k") == (False, True)
    # This checks the local multiplicity mechanism, not optimality.


def charge():
    v = set("xyuv")
    g = {edge(*p) for p in ("xy", "vx", "vy", "ux", "uy")}
    n = len(v)
    codes = [len(neighbours(g, x) & neighbours(g, y)) for x, y in g]
    total = same = split = 0
    for i, a, b in product(v, repeat=3):
        r, left, right = (neighbours(g, y) for y in (i, a, b))
        for p in g:
            if p <= r and p <= left | right:
                total += 1
                if p <= left or p <= right:
                    same += 1
                else:
                    split += 1
    assert same and split
    assert Fraction(total, n**3) <= (Fraction(2*sum(t*t for t in codes), n**2)
                                     + Fraction(2*9*sum(codes), n**3))
    print("Common and separate competitors:", same, split)


if __name__ == "__main__":
    paths()
    double_birth()
    charge()
