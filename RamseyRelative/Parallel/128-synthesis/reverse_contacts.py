"""Finite checks for ReverseContacts. No search over hosts."""
from itertools import combinations, product
from protected_payment import edge, host, subsets, safe
from spine_refunds import attach, graph


def check_family(p, extra=False):
    ids = range(p)
    x, y, sites = [list(a+str(i) for i in ids) for a in "xys"]
    w = {(i, j): f"w{i}.{j}" for i, j in combinations(ids, 2)}
    g = set()
    for i in ids:
        g |= graph(("z", x[i], y[i]))
    for (i, j), t in w.items():
        g |= graph(("z", x[i], y[j]), (t, x[i], y[j]))
    if extra:
        g |= graph(("z", x[-1], y[0]))
    old = host(g)
    rows = {sites[i]: set(x[:i]+y[i+1:]) | {t for k, t in w.items() if i in k}
            for i in ids}
    assert all(safe(old, r) for r in rows.values())
    base = {e for e in g if "z" not in e}
    base.discard(edge(x[-1], y[0]))
    raw = attach(base, rows)
    bad = set(sites) | set(w.values()) | {y[0], x[-1]}
    cap = len(w)+p+1
    if not extra:
        assert safe(host(raw), bad) and len(bad) > cap
    d = {edge(x[j], y[i]) for i in ids for j in ids if i <= j}
    new = host(raw | d)
    assert d <= new
    labels = set().union(*g)
    assert max(len(s) for s in subsets(labels) if safe(old, s)) <= cap
    assert len(set().union(*raw))-len(labels) == p-1
    for s in subsets(set().union(*raw)):
        if not safe(new, s):
            continue
        split = max((i for i in ids if x[i] in s), default=-1)
        choice = [y[i] if i <= split else x[i] for i in ids if sites[i] in s]
        t = (s-set(sites)) | set(choice)
        assert safe(old, t) and len(t) == len(s) <= cap


def check_paths():
    # Force x0 and y2 by old y0 and x2. Direct reverse cells miss this.
    edges = {(0, 1), (1, 2)}
    old = {"y0", "x2"}
    assert all(not {f"y{i}", f"x{j}"} <= old for i, j in edges)
    assert not any(a and not c and all(bits[i] <= bits[j] for i, j in edges)
                   for bits in product((0, 1), repeat=3) for a, b, c in [bits])
    for s in subsets({"x0", "y0", "x1", "y1", "x2", "y2"}):
        if any({f"y{i}", f"x{j}"} <= s for i in range(3) for j in range(i, 3)):
            continue
        assert any(all(bits[i] <= bits[j] for i, j in edges)
                   and all(("x" if b else "y")+str(i) not in s for i, b in enumerate(bits))
                   for bits in product((0, 1), repeat=3))


if __name__ == "__main__":
    check_paths()
    check_family(2)
    check_family(3)
    check_family(2, extra=True)
    print("Reverse contacts: transitive closure, order gain and private opposite edge passed")
