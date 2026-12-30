"""Local controls for Coupled.md, independent of Ramsey orders."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def subsets(s):
    for k in range(len(s)+1):
        for part in combinations(s, k):
            yield frozenset(part)


def exchange():
    ids = frozenset(range(3))
    masks = list(subsets(ids))
    totals = [0]*4
    for arcs in subsets([(i, j) for i in ids for j in ids if i != j]):
        for left, right in product(masks, repeat=2):
            # Maximum simultaneous retention from the two shores off contacts.
            alpha = max(len(a)+len(b) for a in masks if not a & left
                        for b in masks if not b & (right | a)
                        if not any(i in b and j in a for i, j in arcs))
            def separates(cut):
                reached = left-cut
                for _ in ids:
                    reached |= {j for i, j in arcs if i in reached and j not in cut}
                return not reached & right
            minimum = next(len(cut) for cut in masks if separates(cut))
            assert minimum == 3-alpha
            totals[minimum] += 1
    print("exchange deficits 0 to 3", *totals)


def repairs():
    # Two pinned tips, with one extra position in each layer.
    bridges = [(0, 3), (1, 4)]
    pairs = [(0, 2), (1, 2), (3, 5), (4, 5), (2, 5)]
    states = list(product(range(2), repeat=6))
    count = impossible = 0
    for x, y in product(range(2), repeat=2):
        old = (0, 0, x, 0, 0, y)
        for signs in product((-1, 0, 1), repeat=len(pairs)):
            # -1 omits the constraint. 0 is negative, 1 positive.
            if signs[-1] == 1:
                continue
            cs = [(a, b, s) for (a, b), s in zip(pairs, signs) if s >= 0]
            if any(old[a] == old[b] == s for a, b, s in cs):
                continue
            arrows = set()
            forbidden = []
            for a, b, s in cs:
                if old[a] == old[b]:
                    forbidden.append((a, b))
                else:
                    arrows.add((a, b) if old[a] == s else (b, a))
            for choice in product(*bridges):
                forced = set(choice)
                for _ in old:
                    forced |= {a for a, b in arrows if b in forced}
                clash = any(a in forced and b in forced for a, b in forbidden)
                feasible = any(all(t[i] for i in choice) and
                               all(not t[a] == t[b] == s for a, b, s in cs)
                               for t in states)
                assert feasible != clash
                count += 1
                impossible += clash
    print("requests", count, "infeasible", impossible)


if __name__ == "__main__":
    exchange()
    repairs()
