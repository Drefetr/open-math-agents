"""Finite checks for PatternCrowding.md. No asymptotic constants assumed."""
from itertools import combinations, product
from random import Random
from cut_rewiring import conflicts, edge, powers, safe


def check(v, g, rng):
    bad = conflicts(v, g)
    choices = safe(v, g)
    c = max(map(len, choices))
    independent = [s for s in choices if not any(e <= s for e in g)]
    def alpha(s):
        return max(len(t) for t in independent if t <= s)

    count = 0
    for _ in range(12):
        t = rng.choice([s for s in choices if len(s) >= c-1])
        q = rng.choice(powers(t))
        rest = t-q
        a = c-len(rest)
        lists = {y: [b-{y} for b in bad if y in b and b-{y} <= rest]
                 for y in v-t}
        single = [frozenset()] + [frozenset([z]) for z in rest]
        patterns = rng.sample(powers(rest), min(5, 2**len(rest)))
        for menu in (single, patterns):
            groups = {}
            for y, row in lists.items():
                allowed = [p for p in menu if not any(b <= (rest-p)|{y} for b in bad)]
                assert set(allowed) == {p for p in menu if all(p & f for f in row)}
                if menu is single:
                    assert bool(allowed) == (not any(x.isdisjoint(z) for x,z in combinations(row,2)))
                if allowed:
                    groups.setdefault(rng.choice(allowed), set()).add(y)
            for keys in powers(groups):
                assert alpha(set().union(*(groups[p] for p in keys))) <= a+len(set().union(*keys))
            for r in (1,2,3):
                light = [s for s in groups.values() if r*len(s)<=c]
                size = sum(map(len,light))
                heavy = [s for s in groups.values() if r*len(s)>c]
                assert not heavy or len(heavy)*c < r*sum(map(len,heavy))
                # Conditional expectation derandomization of the bin argument.
                bins = [set() for _ in range(r)]
                for s in light:
                    dest = min(bins, key=lambda u: sum(edge(x,y) in g for x,y in product(s,u)))
                    dest.update(s)
                assert 2*r*sum(e<=u for e in g for u in bins) <= 2*c*size
                assert sum(alpha(u) for u in bins) <= r*a+sum(len(p) for p,s in groups.items() if r*len(s)<=c)
            count += 1

        for limit in (1,2,3):
            loads = {z:0 for z in rest}
            failed = []
            for y,row in lists.items():
                pair = next(((f,h) for f,h in combinations(row,2) if not f & h
                             and all(loads[z]<limit for z in f|h)), None)
                if pair is None:
                    failed.append(y)
                else:
                    for z in set.union(set(pair[0]),pair[1]):
                        loads[z] += 1
            full = {z for z in loads if loads[z]==limit}
            assert limit*len(full)<=4*(len(lists)-len(failed))
            for y in failed:
                assert any(all((full|p)&f for f in lists[y]) for p in single)
    return count


if __name__ == '__main__':
    rng = Random(151)
    n = 0
    for _ in range(60):
        v = set(range(9))
        g = set()
        for x,y in combinations(v,2):
            common = {z for z in v if edge(x,z) in g and edge(y,z) in g}
            if rng.random()<0.45 and not any(e<=common for e in g):
                g.add(edge(x,y))
        n += check(v,g,rng)
    print('pattern checks',n)
