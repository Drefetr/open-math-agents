"""Regression checks for ProtectedSites.md, with assertions enabled."""
from itertools import combinations, product

from cut_rewiring import edge, conflicts, powers


def module():
    points = set(range(6))
    labels = {"a", "b"}
    v = labels | set(range(12))
    g = ({edge(i, x) for i in labels for x in points}
         | {edge(x, x+6) for x in points}
         | {edge(x, x+1) for x in (6, 8, 10)})
    assert conflicts(v, g) == g
    old = [u for u in powers(v) if not any(e <= u for e in g)]
    assert max(len(u)+bool(u & labels) for u in old) == 6
    tops = [u for u in old if len(u) == 6]
    assert all(all(u & {x, x+1} for x in (0, 2, 4)) for u in tops)
    records = {edge(i, j) for i, j in product(range(2), range(2, 4))}
    most_complete = most_filtered = 0
    for left in powers(points):
        loss = {"A": left, "B": points-left}
        out = g | {edge("A", "B")} | {
            edge(i, x) for i in loss for x in points-loss[i]}
        assert conflicts(v | set(loss), out) == out
        protected = {i for i in loss if not any(e <= loss[i] for e in records)}
        most_filtered = max(most_filtered, len(protected))
        most_complete = max(most_complete, sum(len(a) < 2 for a in loss.values()))
        live = {i for i in loss if any(u & points <= loss[i] for u in tops)}
        assert not live & protected
        if left == points:
            assert live == {"A"}
        if left == {0, 1}:
            assert protected == set(loss) and not live
    assert (most_complete, most_filtered) == (1, 2)
    print("Maximum protected count with complete and filtered pairs:",
          most_complete, most_filtered)


def exchange():
    # Each side of K2,2 is a largest protected set with two parallel
    # contact decisions per template edge and complete pair graphs.
    a, d = set("ab"), set("ij")
    bits = list(product(sorted(a), sorted(d), range(2)))
    def protected(orient):
        lost = [bit[side] for bit, side in zip(bits, orient)]
        return {i for i in a | d if lost.count(i) <= 1}
    assert max(len(protected(o)) for o in product(range(2), repeat=8)) == 2
    assert protected([1]*8) == a
    pairs = {i: list(combinations([b for b in bits if b[1] == i], 2))
             for i in d}
    for w in powers(a):
        assert sum(all(any(b[0] in w for b in pair) for pair in pairs[i])
                   for i in d) <= len(w)
    for prices in product(range(4), repeat=2):
        price = dict(zip(sorted(a), prices))
        charge = sum(min(sum(price[b[0]] for b in pair) for pair in pairs[i])
                     for i in d)
        assert charge <= 2*sum(prices)
    print("Exchange and whole-pair price checks passed")


if __name__ == "__main__":
    module()
    exchange()
