"""Finite checks of opposite-shore payment and the path switch example."""
from itertools import product
from coded_veto import subsets, switches


def code():
    # Five sites on a pentagon. Colours 0 and 1 are reused at distance three.
    words = [(0,)+tuple(map(int, w)) for w in ("000", "001", "111", "110", "010")]
    colours = [0, 1, 0, 1, 2]
    assert len(set(words)) == 5
    rows = []
    for v, word in enumerate(words):
        contacts = set()
        for i, bit in enumerate(word):
            contacts.add((i, bit, colours[v]))
            for step in (-1, 1):
                contacts.add((i, bit, 3+(v+step) % 5))
        rows.append(contacts)
    for v, row in enumerate(rows):
        assert not row & rows[(v+1) % 5]
        assert all(len({b for j, b, x in row if j == i}) == 1 for i in range(4))
    paid = (0, 1, 8)
    for pattern in product(range(2), repeat=4):
        for j in subsets(5):
            if any((x+1) % 5 in j for x in j):
                continue
            parts = [set(), set(), set()]
            for v in j:
                count = sum(a == b for a, b in zip(words[v], pattern))
                parts[min(count, 2)].add(v)
            hits = [{paid} if pattern[0] else set()]
            for k in (1, 2):
                hits.append({(i, b, x) for v in parts[k] for i, b, x in rows[v]
                             if b == pattern[i] and (x < 3) == (k == 1)})
            assert all(len(h) >= len(p) for h, p in zip(hits, parts))
            assert len(set.union(*hits)) == sum(map(len, hits))


def host():
    # Two blocks, two coordinates, single-point shores.
    labels = set(range(8))
    options = [{base+a, base+2+b} for base in (0, 4)
               for a, b in product(range(2), repeat=2)]
    f = len(options)
    tree = switches(list(range(f)))
    levels = len(labels)
    paths = sum(len(labels-a) for a in options)
    cap = levels*(paths+f)+2
    # Single path contributes one unless both endpoints are taken.
    for a, b in product((0, 1), repeat=2):
        assert max(x+y for x, y in product((0, 1), repeat=2)
                   if not (a*x or x*y or y*b)) == 1-a*b
    choices = [(s, len(s)+sum(not (l & s and r & s) for l, r in tree))
               for s in subsets(f)]
    ranks = {}
    for t in subsets(8):
        if any(x ^ 1 in t for x in t):
            continue
        level = max(count+paths-sum(len(t-options[i]) for i in s)
                    for s, count in choices)
        rank = len(t)+levels*level
        assert rank <= cap
        assert (rank == cap) == (t in options)
        if rank > cap-2:
            assert min(len(a-t) for a in options) <= cap-rank
        ranks[frozenset(t)] = rank
    for y in subsets(8):
        drop = cap-max(r for t, r in ranks.items() if not t & y)
        assert 2*drop <= len(y)
        can_hit = any(not t & y and all(a & (t | y) for a in options)
                      for t in ranks)
        if can_hit:
            assert y & set(range(4)) and y & set(range(4, 8))
        if y == {1, 5}:
            assert can_hit


if __name__ == "__main__":
    code()
    host()
    print("Three payment ranges, path switches and necessary deletions passed.")
