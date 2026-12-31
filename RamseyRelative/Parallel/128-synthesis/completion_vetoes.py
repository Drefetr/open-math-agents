"""Finite checks for CompletionVetoes.md. Run with assertions enabled."""
from itertools import combinations, product
from random import Random
from common_witnesses import double
from cut_rewiring import edge, conflicts, safe, powers
from matched_contacts import nb


def install(g, labels, lists):
    f = double(g, labels)
    lost = {}
    for i, row in lists.items():
        assert not any(e <= row for e in g)
        common = nb(g, i) & set().union(*(nb(g, z) for z in row))
        assert len(common) <= 1 and not common & labels
        lost[i] = common
        for w in common:
            f.remove(edge(-i, w))
    for i, row in lists.items():
        for z in row:
            f.add(edge(-i, z))
    for i, row in lists.items():
        assert all(not nb(f, -i) & nb(f, z) for z in row)
    return f, lost


def projected():
    rng = Random(151)
    v = set(range(1, 8))
    a = {1, 2, 3}
    u = 2
    counts = [0]*4
    for _ in range(48):
        g = set()
        for i, j in combinations(v, 2):
            d = nb(g, i) & nb(g, j)
            if rng.random() < .42 and not any(e <= d for e in g):
                g.add(edge(i, j))
        old = set(safe(v, g))
        cap = max(len(t)+min(u, len(t & a)) for t in old)
        for f in ({1, 2}, a):
            lists = {i: set() for i in f}
            for z in sorted(v-a):
                for i in rng.sample(sorted(f), len(f)):
                    row = lists[i] | {z}
                    d = nb(g, i) & set().union(*(nb(g, p) for p in row))
                    if len(d) <= 1 and not d & a and not any(e <= row for e in g):
                        lists[i] = row
                        break
            out, lost = install(g, f, lists)
            for sel in safe(v | {-i for i in f}, out):
                base = sel & v
                js = {-i for i in sel if i < 0}
                drop = base & set().union(*(lost[i] for i in js-base))
                t = (base-drop) | js
                assert t in old and len(t) >= len(base)
                counts[0] += 1
                counts[1] += bool(drop)
                if (len(sel) >= cap and len(f) == u) or len(sel) > cap:
                    assert len(drop) == len(js-base)
                if len(f) == u:
                    assert len(sel) <= cap
                    if len(sel) == cap and base & (a-f):
                        counts[2] += 1
                        assert js == f and len(t) == cap-u
                        assert not t & set().union(*lists.values())
                elif len(sel) > cap:
                    counts[3] += 1
                    assert js == a and len(t) == cap-u
                    assert not t & set().union(*lists.values())
    assert all(counts)
    return counts


def control(k):
    # Representatives of the two-region construction. Path interiors are
    # private and touch no label or w. Their common constant cancels.
    a = set(range(1, k+2))
    w = k+2
    tips = set(range(w+1, w+5))
    b = 3*len(tips)+6+2*(k-1)
    r = set(range(w+5, w+5+b-2*k-1))
    g = {edge(1, 2)} | {edge(w, z) for z in a | r}
    g.update(edge(i, z) for i in (1, 2) for z in tips)
    for i in a:
        assert all(nb(g, i) & nb(g, z) == {w} for z in r)
        out, loss = install(g, a, {i: r})
        assert loss[i] == {w}
        bad = conflicts(a | {-j for j in a} | tips | {w} | r, out)
        assert all(edge(-i, z) in bad for z in r)
        # At fixed original and copy labels the first region loses two
        # per represented label. Only w contacts changed, so tip losses
        # for the old core remain valid. The second region is forbidden
        # when the owner is present. The w-leaf contribution cancels.
        maxima = [0, 0]
        for old, sites in product(powers(a), repeat=2):
            first = b-2*len(old | sites)
            for veto in (0, 1):
                second = 0 if veto and i in sites else len(r)
                value = len(old)+len(sites)+max(first, second)
                maxima[veto] = max(maxima[veto], value)
        assert maxima == [b+1, b]


if __name__ == "__main__":
    print("Selections, paid losses, unused-label maxima, excesses", projected())
    for k in (1, 2, 5):
        control(k)
    print("Common bridge and second-region vetoes passed")
