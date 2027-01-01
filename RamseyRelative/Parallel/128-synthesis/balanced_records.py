"""Local checks for BalancedRecords. No Ramsey table or cap search."""
from itertools import product
from math import comb
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets, rank

rng = Random(151)


def classes(v,g):
    groups = {}
    for x in v:
        n = frozenset(y for y in v-{x} if e(x,y) in g)
        groups.setdefault(n,set()).add(x)
    return list(groups.values())


def phi(v,g):
    return sum(comb(len(c),2) for c in classes(v,g))


def sample():
    yes = no = marked = lifted = 0
    for _ in range(240):
        p = set(range(4))
        a,b = {0,2},{1,3}
        w = set(range(4,10))
        v = w|p
        g = {e(0,1),e(1,2),e(2,3)}
        for edge in pairs(v):
            if edge & w and rng.random() < .26:
                g.add(edge)
        try:
            f = conflicts(v,g)
        except AssertionError:
            continue
        bare = not any(len(c)==3 and c & p for c in f)
        blocks = [s for s in subsets(w) if safe(s,f) and
                  not safe(s | a,f) and not safe(s | b,f)]
        tests = [t for t in subsets(w) if safe(t,g) and all(t&s for s in blocks)]
        choices = [(x,y) for x in tests for y in tests if not x&y]
        if bare:
            x,y = [{z for z in w if any(e(z,i) in g for i in shore)}
                   for shore in (a,b)]
            cross = [(i,j) for i in x for j in y if safe({i,j},f)]
            left = {i for i,j in cross}
            right = {j for i,j in cross}
            assert bool(choices) == (not x&y and safe(left,g) and safe(right,g))
            if not choices:
                no += 1
                cycle = (any(e(i,0) in g and e(i,3) in g for i in x&y)
                         or any(e(i,j) in g and e(i,u) in g and e(j,vv) in g
                                for i,j in product(w,repeat=2) if i!=j
                                for u,vv in [(0,2),(1,3)]))
                assert cycle
        if not choices:
            continue
        yes += 1
        x,y = rng.choice(choices)
        out = {d for d in g if d<=w} | {e(i,j) for i in a for j in b}
        out.update(e(i,j) for shore,test in [(a,x),(b,y)] for i in shore for j in test)
        fo = conflicts(v,out)
        assert rank(v,fo) <= rank(v,f)
        if not bare:
            marked += 1
            assert len(out-fo) < len(g-f)
        if len(classes(v,g)) != len(v):
            continue
        # Make physical twin classes. The expanded tests still witness
        # the original four representatives, even with extra copies
        # present if they include all such copies of the contacted side.
        sizes = [2,1,1,2] + [rng.randint(1,2) for i in w]
        copies = {i: {(i,j) for j in range(sizes[i])} for i in v}
        allv = set().union(*copies.values())
        outer = set().union(*(copies[i] for i in w))
        old = {e(u,z) for i,j in g for u in copies[i] for z in copies[j]}
        bad = conflicts(allv,old)
        # An old test at the four representatives must also catch
        # relevant other copies of the opened classes. Find extensions
        # directly and skip instances where they do not exist.
        opened = {(i,0) for i in p}
        ext = allv-opened
        extra = ext-outer
        orig_a,orig_b = [{(i,0) for i in side} for side in (a,b)]
        denied = [s for s in subsets(ext) if safe(s,bad)
                  and not safe(s|orig_a,bad) and not safe(s|orig_b,bad)]
        def extensions(test):
            base = set().union(*(copies[i] for i in test))
            return [base|s for s in subsets(extra) if safe(base|s,old)
                    and all((base|s)&d for d in denied)]
        possible = [(u,z) for u in extensions(x) for z in extensions(y) if not u&z]
        if not possible:
            continue
        lifted += 1
        new = {e(u,z) for i,j in out for u in copies[i] for z in copies[j]}
        assert rank(allv,conflicts(allv,new)) <= rank(allv,bad)
        assert phi(allv,new) >= phi(allv,old)+4
        for j in (2,3):
            high = {i for i in v if sizes[i]>=j}
            assert j*rank(high,conflicts(high,g)) <= rank(allv,bad)
    assert min(yes,no,marked,lifted)>0
    return yes,no,marked,lifted


if __name__ == "__main__":
    print("two tests, bare obstructions, mark drops, class lifts:", sample())
