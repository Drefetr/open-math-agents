"""Small regression tests for SpineRefunds. No graph search."""
from itertools import combinations, product
from protected_payment import edge, host, subsets, safe


def graph(*triangles):
    return {edge(x, y) for t in triangles for x, y in combinations(t, 2)}


def attach(g, rows):
    return g | {edge(i, a) for i, r in rows.items() for a in r}


def check(g, rows, pairs):
    old = host(g)
    h = attach({e for e in g if "z" not in e}, rows)
    new = host(h)
    assert all(frozenset(p) in new for p in pairs.values())
    for s in subsets(set().union(*g, *h)-{"z"}):
        if not safe(new, s):
            continue
        choices = [set(pairs[i])-s for i in rows if i in s]
        for returned in product(*choices):
            t = (s-rows.keys()) | set(returned)
            assert len(t) == len(s) and safe(old, t)
    return h


def rank(g, isolates=""):
    c = host(g)
    return max(len(s) for s in subsets(set(isolates).union(*g)) if safe(c, s))


def marks(g):
    return len(g - host(g))


def fan():
    g = graph("zxy", "zuv", "xab", "ycd", "uef", "vgh") | {edge("z", "t")}
    base = {e for e in g if "z" not in e}
    h = check(g, {"i": "abcd", "j": "efgh"}, {"i": "xy", "j": "uv"})
    assert rank(g) == rank(base, "t") == rank(h, "t") == 9
    assert len(set("t").union(*h)) == len(set().union(*g)) + 1
    h = check(g, {"i": "ac"}, {"i": "xy"})
    assert marks(h) < marks(g)
    labels = dict(zip("xyuv", ("ab", "cd", "ef", "gh")))
    assert all(set(labels[x]).isdisjoint(labels[y]) for x, y in ("xy", "uv"))


def interference():
    g = graph("zxy", "zuv", "zxu", "xuw")
    base = {e for e in g if "z" not in e}
    assert rank(g) == 4
    check(g, {"i": "uw"}, {"i": "xy"})
    check(g, {"j": "xw"}, {"j": "uv"})
    h = attach(base, {"i": "uw", "j": "xw"})
    assert safe(host(h), set("yvwji")) and rank(h) == 5
    h = check(g, {"i": "w", "j": "w"}, {"i": "xy", "j": "uv"})
    assert rank(h) <= 4


if __name__ == "__main__":
    fan()
    interference()
    print("Spine refunds: common deletion, mark descent and interference passed")
