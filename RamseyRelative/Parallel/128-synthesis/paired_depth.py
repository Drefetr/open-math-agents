"""Small deterministic projection and charge checks for PairedDepth.md."""
from itertools import combinations
from random import Random
from cut_rewiring import edge, safe
from marked_depth import marks, nb


def check(v, e, a, b, mode):
    # Labels 0 and 1. Mode 1 shortens one prefix, mode 2 overdrafts it.
    m = marks(v, e)
    common = sorted(nb(e, 0) & nb(e, 1))
    t = len(common)
    if mode:
        assert edge(0, 1) not in e and nb(m, 0)
        assert not (set(common) & (nb(m, 0) | nb(m, 1)))
        z = min(nb(m, 0))
    sites = [list(range(len(v), len(v)+a)), list(range(len(v)+a, len(v)+a+b))]
    f = set(e)
    loss = {}
    for x in range(2):
        order = common if not x else common[::-1]
        for i, s in enumerate(sites[x], 1):
            last = x == 0 and i == a
            loss[s] = set(order[:i-int(last and mode == 1)])
            if last and mode:
                loss[s].add(z)
            f.update(edge(s, w) for w in nb(e, x)-loss[s])
    for i, s in enumerate(sites[0], 1):
        for j, u in enumerate(sites[1], 1):
            if edge(0, 1) in e or i+j-int(mode == 1 and i == a) >= t:
                f.add(edge(s, u))
    out = v | set(sum(sites, []))
    added = len(marks(out, f))-len(m)
    bill = a*len(nb(m, 0))+b*len(nb(m, 1))
    assert added <= bill
    if mode or edge(0, 1) in m:
        assert added < bill

    old = set(safe(v, e))
    both = extra = 0
    for q in safe(out, f):
        u = q & v
        assert u in old
        ids = [[i for i, s in enumerate(side, 1) if s in q] for side in sites]
        labels = {x for x in range(2) if ids[x]}
        price = sum(max(idx) for idx in ids if idx)
        if len(labels) == 2:
            both += 1
            assert price <= t-1+int(mode == 1)
            if mode == 2:
                assert not u.intersection(common)
        deleted = set()
        for x in labels-u:
            deleted.update(loss[sites[x][ids[x][0]-1]] & u)
        restored = (u-deleted) | labels
        assert restored in old
        if len(restored) < len(q)-price:
            assert mode == 2 and labels == {0} and ids[0] == [a]
            assert loss[sites[0][-1]] <= u and 0 not in u
            extra += 1
    return both, extra


if __name__ == '__main__':
    rng = Random(151)
    both = extra = 0
    for _ in range(60):
        v, e = set(range(7)), set()
        for x, y in combinations(v, 2):
            shared = nb(e, x) & nb(e, y)
            if rng.random() < .53 and not any(p <= shared for p in e):
                e.add(edge(x, y))
        both += check(v, e, rng.randint(1, 2), rng.randint(1, 2), 0)[0]
    for t in range(2, 5):
        e = {edge(x, w) for x in (0, 1) for w in range(2, t+2)}
        e.update([edge(0, t+2), edge(0, t+3), edge(t+2, t+3)])
        for mode in (1, 2):
            count, over = check(set(range(t+4)), e, 2, 2, mode)
            both += count
            extra += over
    assert both and extra
    for a in range(1, 15):
        for b in range(1, 15):
            for t in range(1, a+b+3):
                cost = sum(i+j < t for i in range(1, a+1) for j in range(1, b+1))
                assert cost < sum(min(i, t) for h in (a, b) for i in range(1, h+1))
    print('Both labels selected, exceptional losses:', both, extra)
