"""Small exact checks of RegionalRows.md. Uses only Python's standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers, safe
from matched_contacts import nb


def check():
    old = set(range(7))
    graph = {edge(i, j) for bank in [{0, 1, 2}, {3, 4, 5}]
             for i, j in combinations(bank, 2)}
    z = {2}
    h = old-z
    w = h-{6}
    g = {e for e in graph if e <= h}
    bad = conflicts(h, g)
    assert edge(0, 1) in bad and edge(0, 1) not in conflicts(old, graph)
    selections = safe(h, g)
    sites = [7, 8, 9]
    q = {edge(7, 8), edge(8, 9)}
    new = 10
    # The contact pool has six members. Test all histories, including repeats.
    hits, seen = Counter(), set()
    for label, *centres in product(sorted(h), repeat=4):
        closed = {label} | nb(g, label)
        rows, domains = {}, {}
        for v, x in zip(sites, centres):
            forbidden = closed | set().union(*(row for u, row in rows.items()
                                               if edge(u, v) in q))
            domains[v] = w-forbidden
            rows[v] = nb(g, x) & domains[v]
            if nb(g, x) & (forbidden-closed):
                seen.add("earlier")
        f = g | q | {edge(v, a) for v in sites for a in rows[v]}
        f.add(edge(label, 7))
        f |= {edge(new, a) for a in nb(g, label) | nb(q, 7)}
        out_bad = conflicts(h | set(sites) | {new}, f)
        assert bad <= out_bad and q <= out_bad
        assert all(not set.intersection(*(nb(f, i) for i in c))
                   for c in out_bad if len(c) == 3)
        # All intact centre blockers in a domain still work after enlargement.
        for v, x in zip(sites, centres):
            for c in bad:
                if x in c and c-{x} <= domains[v]:
                    assert (c-{x}) | {v} in out_bad
                    seen.add(len(c))
        events = set()
        for fresh in powers(set(sites) | {new}):
            tests = [c & h for c in out_bad-bad if c-h <= fresh]
            for orig in selections:
                if any(c <= orig for c in tests):
                    continue
                u = set(orig)
                actual = fresh & set(sites)
                additional = set()
                if new in fresh:
                    if label in u:
                        additional.add(7)
                    else:
                        u.add(label)
                        seen.add("restored")
                assert not any(c <= u for c in bad)
                assert not any(e <= actual | additional for e in q)
                assert len(u)+len(actual | additional) == len(orig)+len(fresh)
                if len(orig)+len(fresh) <= 5:
                    continue
                if additional:
                    seen.add("virtual")
                for v in actual:
                    x = centres[v-7]
                    d = u & domains[v]
                    assert x in d or not any(c <= d | {x} for c in bad)
                events.add(frozenset(u))
        hits.update(events)
    assert seen == {2, 3, "earlier", "restored", "virtual"}
    # For each fixed U replay the worst conditional pass fraction over all
    # histories, separately for each independent site and the virtual role.
    for u, count in hits.items():
        assert len(u) == 4  # only both endpoints of the path can give excess
        # Condition first on the label, then on site 7, then on site 8.
        bound = Fraction(0)
        for y in h:
            domain = w-({y} | nb(g, y))
            def rate(d):
                a = d & u
                return Fraction(sum(not any(c <= a | {x} for c in bad)
                                    for x in h), len(h))
            last = max(rate(domain-nb(g, x)) for x in h)
            bound += (rate(domain)+int(y in u))*last/len(h)
        assert Fraction(count, len(h)**4) <= bound
    assert hits
    print("Checked", len(h)**4, "histories with", len(hits), "decoded excess bases.")


if __name__ == "__main__":
    check()
