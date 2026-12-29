"""Generate the complete hit list at cost <=3 by extending sorted prefixes."""
from itertools import combinations

if not __debug__:
    raise SystemExit("enable assertions")

V = range(13)
N = [{(i+d) % 13 for d in (-5, -1, 1, 5)} for i in V]
supports = [set(t) for t in combinations(V, 4) if all(not N[i].intersection(t) for i in t)]
avoid = [t for t in supports if 0 not in t]
through = [t for t in supports if 0 in t]


def extend(prefix, start, cost):
    if all(prefix & t for t in avoid):
        misses = sum(1 << k for k, t in enumerate(through) if not t & prefix)
        print(sum(1 << i for i in prefix), cost, misses)
    for i in range(start, 13):
        new_cost = cost + len(N[i] & prefix)
        if new_cost <= 3:
            extend(prefix | {i}, i+1, new_cost)


extend(set(), 0, 0)
