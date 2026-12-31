"""Small regression checks for ResponseLoads.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from cut_rewiring import conflicts, edge, powers, rank
from shore_copies import neighbours


def events(vertices, graph, size):
    bad = conflicts(vertices, graph)
    return {frozenset(t) for t in combinations(vertices, size)
            if not any(b <= set(t) for b in bad)}


def star(t):
    leaves = set(range(2*t))
    old = leaves | set("oz")
    free = set(range(2*t, 4*t-1))
    sites = free | set("ab")
    cap = 2*t+2
    g = {edge("o", x) for x in leaves}
    assert rank(old, g) == cap-1
    base = g | {edge("a", "b")}
    live = {}
    for a in powers(leaves):
        graph = base | {edge("a" if x in a else "b", x) for x in leaves}
        live[a] = events(old | sites, graph, cap+1)
        j = len(a)
        assert len(live[a]) == (comb(2*t+j, cap) + comb(4*t-j, cap)
                                + comb(4*t, cap+1))
    centre = frozenset(range(t))
    before = live[centre]
    assert len(before) == min(map(len, live.values()))
    whole = split = 0
    loads = Counter()
    for i, missing in (("a", leaves-centre), ("b", set(centre))):
        for packet in [missing] + [{x} for x in missing]:
            after = live[centre ^ packet]
            killed = {e for e in before if i in e and e & packet}
            assert killed == before-after
            assert len(after-before) >= len(killed)
            if len(packet) == 1:
                split += len(killed)
            else:
                whole += len(killed)
            for e in after-before:
                loads[e] += Fraction(1, 2)
    assert max(loads.values()) == 1
    assert whole < split and (whole+split)/2 <= len(loads)
    assert 3*split == cap*whole
    assert max(len(e & (leaves-centre)) for e in before if "a" in e) == t
    print("Star, t, whole and split incidences:", t, whole, split)


def doubles():
    for loss_only in (False, True):
        pairs = ["xy", "vx", "vy", "ux", "wy"]
        if loss_only:
            pairs += ["vs", "vt", "xs", "yt"]
        g = {edge(*p) for p in pairs}
        old = set().union(*g) | {"z"}
        cap = rank(old, g)+1
        dummy = set(range(cap-1))
        sites = set("ijk") | dummy
        q = {edge("i", "j"), edge("k", "j")}
        rows = {i: neighbours(g, y) for i, y in zip("ijk", "uvw")}
        assert rows["i"] == {"x"} and rows["k"] == {"y"}
        base = g | q | {edge("j", x) for x in rows["j"]-set("xy")}

        def at(x, y):
            return events(old | sites, base | {edge("x", x), edge("y", y)}, cap+1)

        before = at("j", "j" if loss_only else "k")
        moves = [at("i", "j"), at("j", "k")] if loss_only else [
            at("i", "k"), at("j", "j")]
        selected = set("jxy") if loss_only else set("jx")
        witness = frozenset(selected | set(range(cap+1-len(selected))))
        assert witness in (moves[0] & moves[1])-before
        print("Double birth:", "two losses" if loss_only else "gain and loss")


if __name__ == "__main__":
    star(2)
    doubles()
