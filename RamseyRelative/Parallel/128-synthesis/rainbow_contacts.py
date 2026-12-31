"""Local proof checks for RainbowContacts.md. No Ramsey table or graph census."""
from itertools import combinations
from cut_rewiring import conflicts, edge, powers, rank


def intrinsic(v, g, deleted):
    return conflicts(v-deleted, {e for e in g if not e & deleted})


def fits(t, bad):
    return not any(e <= t for e in bad)


def matching(lists, used=frozenset()):
    if not lists:
        return True
    return any(matching(lists[1:], used | f) for f in lists[0] if not f & used)


def certificates(v, g, pool, bans, d):
    c = rank(v, g)
    bad = conflicts(v, g)
    assert fits(pool, bad)
    lists = {i: set() for i in pool}
    for a in powers(pool)[1:]:
        for i in a:
            deleted = a | bans[i]
            local = intrinsic(v, g, deleted)
            for sel in combinations(v-deleted, c-min(len(a),d)+1):
                t = frozenset(sel)
                if fits(t, local):
                    lists[i].update(e-pool for e in bad if i in e and e <= a | t)

    # Test the cover argument directly for every deletion in its size range.
    tests = 0
    for a in powers(pool)[1:]:
        veto = frozenset().union(*(bans[i] for i in a))
        for y in powers(v-pool-veto):
            if len(y) > 3*(len(a)-1):
                continue
            deleted = a | veto | y
            local = intrinsic(v, g, deleted)
            for sel in combinations(v-deleted, c-min(len(a),d)+1):
                t = frozenset(sel)
                if not fits(t, local):
                    continue
                tests += 1
                hits = [e for e in bad if e <= a | t]
                assert hits
                for e in hits:
                    assert e & a and e-pool and not (e-pool) & y
                    assert all(e-pool in lists[i] for i in e & a)
    return lists, tests


def diamonds(p, q):
    pool = set(range(p))
    g = set()
    triples = {}
    for i in pool:
        for j in range(q):
            a,b,t = [(i,j,k) for k in range(3)]
            triples[i,j] = (a,b,t)
            g.update(edge(x,y) for x,y in [(i,a),(i,b),(t,a),(t,b),(a,b)])
    return set().union(*g), g, pool, triples


def check_reservations():
    v,g,pool,triples = diamonds(4,3)
    used = set()
    original = conflicts(v,g)
    for j in range(3):
        for i in sorted(pool):
            a,b,t = triples[i,j]
            local = intrinsic(v,g,pool | used)
            sel = set().union(*(set(u[:2]) for u in triples.values()))-used
            assert fits(sel,local) and {a,b} <= sel
            assert frozenset([i,a,b]) in original
            assert frozenset([a,b,t]) in local and t not in sel
            assert edge(a,b) in intrinsic(v,g,pool | used | {t})
            assert not used & {a,b,t}
            used.update([a,b,t])
    assert used == v-pool


def check_boundary():
    x,y = set(range(4)),set(range(4,8))
    pool = {8,9}
    v = x | y | pool
    g = {edge(i,j) for i in x for j in y}
    g.update(edge(8,i) for i in x)
    g.update(edge(9,i) for i in y)
    assert rank(v,g) == 5
    lists,tests = certificates(v,g,pool,{8:set(),9:set()},2)
    assert all(len(row)==4 for row in lists.values())
    assert matching(list(lists.values()))
    assert all(any(not any(e <= s for e in row) for row in lists.values())
               for s in powers(x | y) if fits(s, intrinsic(v,g,pool)))
    return tests


if __name__ == '__main__':
    v,g,pool,tri = diamonds(2,1)
    for i in pool:
        v.add(("leaf",i))
        g.add(edge(("leaf",i),tri[i,0][2]))
    counts = []
    for bans in ({0:set(),1:set()}, {0:{tri[0,0][2]},1:set()}):
        lists,count = certificates(v,g,pool,bans,2)
        counts.append(count)
        assert matching(list(lists.values())) == (not bans[0])
    # A safe adjacent pair can share an internal label in a triangle.
    pair = set(tri[0,0][:2])
    lists,count = certificates(v,g,pair,{i:set() for i in pair},2)
    assert matching(list(lists.values()))
    # Within one simultaneous selection test every subset of labels.
    for a in powers(pool)[1:]:
        local = intrinsic(v,g,pool)
        t = frozenset(v-pool-{u[2] for u in tri.values()})
        assert fits(t,local) and len(t) == rank(v,g)
        bad = {e for e in conflicts(v,g) if e <= t | a}
        for chosen in powers(bad):
            used = frozenset().union(*chosen)
            if len(used) == sum(map(len,chosen)) and all(e & used for e in bad):
                assert 3*len(chosen) >= len(a)
    check_reservations()
    print('Deletion witnesses:', counts, count, check_boundary(), 'reserved diamonds:',12)
