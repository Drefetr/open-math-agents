"""Direct graph test of the shifted construction on a local family."""
from functools import lru_cache
from itertools import combinations
from trace_window import BASE, NAMES


def graph(verts, edges):
    n = {v: set() for v in verts}
    for a, b in edges:
        assert a != b
        n[a].add(b)
        n[b].add(a)
    assert all(not (n[a] & n[b]) for a in n for b in n[a])
    return n


def alpha(n):
    @lru_cache(None)
    def solve(s):
        if not s:
            return 0
        v = max(s, key=lambda i: len(n[i] & s))
        return max(solve(s - {v}), 1 + solve(s - {v} - n[v]))
    return solve(frozenset(n))


def subsets(s):
    for i in range(len(s) + 1):
        for t in combinations(sorted(s), i):
            yield set(t)


def independent(n, allowed):
    if not allowed:
        yield set()
        return
    v = max(allowed, key=lambda i: len(n[i] & allowed))
    yield from independent(n, allowed - {v})
    for t in independent(n, allowed - {v} - n[v]):
        yield t | {v}


def run(b, extras, single):
    digits, common = set("123"), set("auvw")
    d = common | {"x"}
    sides = [{c + str(i) for i in range(b)} for c in "LR"]
    left, right = sides
    t = {"p"} if single else {"p", "r"}
    f = left | right | t | set("ij") | extras
    edges = [(h, k) for h in digits for k in d if (h, k) != ("3", "x")]
    edges += [(h, k) for h in t for k in "av"] + ["iu", "jw", "ij"]
    edges += [(l, r) for l in left for r in right]
    edges += [(l, "1") for l in left] + [(r, "3") for r in right]
    if "z" in extras:
        edges += ["zx"]
    if single:
        f.update("gh")
        edges += ["ga","hv","gh"]
    host = graph(digits | d | f, edges)
    q = alpha(host)
    assert host["1"] & host["3"] == host["2"] & host["3"] == common
    assert host["1"] & host["2"] == d
    red, blue = [], []
    for e in independent(host, f):
        seen = set().union(*(host[i] for i in e))
        assert not e & seen
        p = d - seen
        if not seen & set("23") and p == {"w", "x"} and len(e) + 2 == q:
            if e & host["v"] and e & host["v"] <= host["a"]:
                red.append(e & host["v"])
        if e & host["a"] and e & host["a"] <= t and "u" not in seen:
            if ("1" not in seen and len(e) == q-1) or (
                    not seen & set("23x") and len(e) == q-2):
                blue.append(e & host["a"])

    caps = []
    for z in subsets(t):
        rows = [host[h.lower()] & f for h in NAMES]
        rows[9] -= z
        rows[11] -= host["a"]
        rows[13] = (rows[13] - host["a"]) | z
        new = [(int(a, 16), int(c, 16)) for a, c in BASE["123"].split()]
        for i, h in enumerate(("w", "x"), 15):
            rows.append(host[h] & f)
            new.extend((i, j) for j in ([0, 1, 2, 5, 7] if h == "w" else [0, 1, 2, 5]))
        new.extend((a, c) for a, c in edges if a in f and c in f)
        new.extend((j, h) for j, row in enumerate(rows) for h in row)
        out = graph(f | set(range(17)), new)
        assert len(out) == len(host) + 9
        cap = alpha(out)
        assert (cap > q + 2) == (any(not z & r for r in red) or any(h <= z for h in blue))
        caps.append(cap)
    if not extras:
        assert q == b + 5 and red == blue == [t]
        assert caps == ([q+3, q+3] if single else [q+3, q+2, q+2, q+3])
    print("single" if single else "double", b, len(extras), len(host), q, caps,
          len(red), len(blue))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for b in (1, 2, 3, 8):
        for extras in (set(), {"z"}):
            run(b, extras, False)
            run(b, extras, True)
