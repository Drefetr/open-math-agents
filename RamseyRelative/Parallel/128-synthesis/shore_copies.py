"""Small controls for ShoreCopies.md. Run with assertions enabled."""
from itertools import combinations, permutations
from cut_rewiring import edge, conflicts, powers, safe


def neighbours(g, a):
    return set().union(*(p for p in g if a in p)) - {a}


def components(g, vertices):
    left = set(vertices)
    while left:
        c = {left.pop()}
        while True:
            extra = left & set().union(*(neighbours(g, a) for a in c))
            if not extra:
                break
            left -= extra
            c |= extra
        yield c


def legal(g, n, j):
    for c in components(g, n):
        if c <= j:
            continue
        if len(c) == 1 or any(len(p & j) != 1 for p in g if p <= c):
            return False
    return True


def install(v, g, order, rows):
    v, g = set(v), set(g)
    image = {a: a for a in v}
    for a in order:
        n = neighbours(g, a)
        j = {b for b in n if image[b] in rows[a] or not neighbours(g, b) & n}
        assert legal(g, n, j)
        old = conflicts(v, g)
        z = a + "'"
        image[z] = a
        v.add(z)
        g.update(edge(z, b) for b in j)
        new = conflicts(v, g)
        assert old <= new
        # Every inverse image choosing one representative per old
        # forbidden point contains a new conflict.
        for p in old:
            if a in p:
                assert any(q <= (p-{a}) | {z} for q in new)
    return v, g, image


def classification():
    for rim in ("ab", "abcde", "abcdef"):
        n = set(rim) | {"i"}
        g = {edge(a, b) for a, b in zip(rim, rim[1:]+rim[:1])}
        g |= {edge("u", b) for b in n}
        old = conflicts(n | {"u"}, g)
        for j in powers(n):
            new = conflicts(n | {"u", "z"}, g | {edge("z", b) for b in j})
            projects = all(any(q <= (p-{"u"}) | {"z"} for q in new)
                           for p in old if "u" in p)
            assert projects == legal(g, n, j)


def cyclic():
    v = set("abc")
    g = {edge(a, b) for a, b in combinations(v, 2)}
    for order in permutations(v):
        out, graph, image = install(v, g, order, dict(a="b", b="c", c="a"))
        for selection in safe(out, graph):
            u = {image[a] for a in selection}
            assert len(u) <= 2 and len(selection)-len(u) <= 1


def modules():
    v = set("uvy")
    g = {edge(a, b) for a, b in combinations(v, 2)}
    out, graph, _ = install(v, g, "uv", dict(u="v", v="u"))
    assert max(map(len, safe(out, graph))) == 3
    for centre, rim in (("u", "vyabc"), ("v", "uydef")):
        v.update(rim)
        g.update(edge(centre, a) for a in rim)
        g.update(edge(a, b) for a, b in zip(rim, rim[1:]+rim[:1]))
    leaves = set("ABCDEF")
    v |= leaves
    g |= {edge(a.lower(), a) for a in leaves}
    assert not any(all(edge(a, b) in g for a, b in combinations(q, 2))
                   for q in combinations(v, 4))
    for a in "uv":
        n = neighbours(g, a)
        assert [j for j in powers(n) if legal(g, n, j)] == [n]
    full, edges, _ = install(v, g, "uv", {a: neighbours(g, a) for a in "uv"})
    assert not any(p <= leaves | {"u", "v", "u'", "v'"} for p in conflicts(full, edges))
    relaxed = conflicts(full, g | graph)
    assert all(edge(a.lower(), a) in relaxed for a in leaves)
    assert {p for p in relaxed if p <= out} == conflicts(out, graph)
    assert not any(p <= {"u'", 'a', 'b'} for p in relaxed)
    assert frozenset('uab') in conflicts(v, g)


if __name__ == "__main__":
    classification()
    cyclic()
    modules()
    print("Shore rule, sequential projection, repeated tips and wheel controls passed.")
