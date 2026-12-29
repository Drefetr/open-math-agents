"""First path check. Verify all local rows, triangles and joint right traces."""
from itertools import combinations, product
from pathlib import Path

# (u_i, v_i, R_i, S_i). The first anchors are the possible weak mates.
TABLES = {
    "star": ([31, 34, 1, 18, 20, 36, 47], [
        (8, 4, [18, 47], [1, 11]),
        (39, 58, [10, 18, 20], [34]),
        (44, 50, [1, 55], [47]),
        (3, 23, [13, 18], [20]),
        (6, 15, [13, 18, 46], [1]),
    ]),
    "path4": ([31, 1, 15, 18, 29, 39, 50], [
        (8, 4, [6, 18], [28, 50]),
        (26, 3, [29, 45, 50, 55], [31]),
        (47, 57, [39], [50]),
        (36, 42, [50, 52], [39]),
        (34, 0, [5, 21, 29], [17, 31]),
    ]),
    "path6": ([1, 14, 16, 29, 31, 43, 45], [
        (4, 55, [14, 25, 28, 39, 42, 57], [1]),
        (0, 53, [43], [14, 17, 29, 31, 45]),
        (3, 26, [29, 45, 50], [31]),
        (56, 19, [14], [16, 21]),
        (2, 11, [14, 28, 30, 42], [16]),
    ]),
}
HERE = Path(__file__).resolve().parent
H = range(5)
LOCAL = [(0,1), (0,2), (0,5), (1,3), (1,4), (2,3), (4,5)]
CROSS = {(0,3), (1,2), (2,0), (3,1)}
LINK = {(0,0), (0,4), (4,0), (4,4), (3,1), (1,3)}
TRIPLES = [{0,3,4}, {1,2,5}]


def cross(name, i, j):
    if j < i:
        return {(v,u) for u,v in cross(name, j, i)}
    if name == "path4" and (i,j) == (0,4):
        return LINK
    if name == "path6":
        if (i,j) == (0,1):
            return LINK
        if (i,j) == (0,4):
            return {(u ^ 1, v) for u,v in LINK}
        if (i,j) == (1,4):
            return CROSS - {(0,3)}
        if i == 0:
            return {(v,u) for u,v in CROSS}
    return CROSS


def bits(xs):
    return sum(1 << x for x in set(xs))


def check(name, anchors, table):
    matrix = (HERE/"graph60.txt").read_text().splitlines()
    assert len(matrix) == 60 and all(len(s) == 60 and set(s) <= set("01") for s in matrix)
    g = [int(s[::-1], 2) for s in matrix]
    if name != "path6":
        assert g[8] >> 31 & 1 and g[31] >> 8 & 1
        g[8] ^= 1 << 31
        g[31] ^= 1 << 8
    for i,j in product(range(60), repeat=2):
        if g[i] >> j & 1:
            assert i != j and g[j] >> i & 1 and not g[i] & g[j]

    def reaches(pool, need):
        if need == 0:
            return True
        while pool.bit_count() >= need:
            v = pool.bit_length()-1
            pool ^= 1 << v
            if reaches(pool & ~g[v], need-1):
                return True
        return False

    all_v = (1 << 60)-1
    assert not reaches(all_v, 13)
    ends = bits(v for row in table for v in row[:2])
    y = bits(anchors)
    assert ends.bit_count() == 10 and y.bit_count() == 7 and not ends & y
    assert all(not g[v] & y for v in anchors)
    e = all_v ^ ends
    right = {}
    for i,(u,v,r,s) in enumerate(table):
        assert g[u] & (ends|y) == 1 << v and g[v] & (ends|y) == 1 << u
        a, b = bits(r), bits(s)
        assert not a & b and not (a|b) & (ends|g[u]|g[v])
        for row in (r,s):
            assert all(not g[z] & bits(row) for z in row)
        right[i] = [a,b,g[u]&e,g[v]&e,g[u]&e,g[v]&e]

    # Check cross-row disjointness, allowing two left endpoint rows to
    # touch across a site edge only for adjacent input endpoints.
    links = {"star": set(), "path4": {(0,4,0,0)},
             "path6": {(0,1,0,0), (0,4,1,0)}}[name]
    sites = {(i,j): set() for i in H for j in range(6)}
    def join(x, z):
        sites[x].add(z)
        sites[z].add(x)
    for i in H:
        for u,v in LOCAL:
            join((i,u), (i,v))
    for i,j in combinations(H, 2):
        for u,v in cross(name,i,j):
            join((i,u), (j,v))
            if u not in (2,3) and v not in (2,3):
                assert (i,j,u%2,v%2) in links
        for a,b in product(range(2), repeat=2):
            if (i,j,a,b) in links:
                assert set(product((a,a+4),(b,b+4))) <= cross(name,i,j)
    for (i,u), ns in sites.items():
        assert (i,u) not in ns
        for j,v in ns:
            assert not ns & sites[j,v]
            assert not right[i][u] & right[j][v]
            if u in (2,3) and v in (2,3):
                assert not right[i][3-u] & right[j][3-v] & y

    for z in anchors[:{"star": 2, "path4": 1, "path6": 0}[name]]:
        assert not g[z] & (right[0][0] | right[0][4])
        for u in (0,4):
            assert not right[0][u] >> z & 1
            for j,v in sites[0,u]:
                if v in (2,3):
                    assert not right[j][3-v] >> z & 1

    choices = [{u for u in range(6) if mask >> u & 1} for mask in range(64)]
    choices = [p for p in choices if all(x not in p or z not in p for x,z in LOCAL)]
    assert [p for p in choices if len(p) >= 3] == TRIPLES

    def compatible(i,p,j,q):
        return not any(u in p and v in q for u,v in cross(name,i,j))

    states = []
    for count in range(1,6):
        for ids in combinations(H,count):
            for labels in product(range(2),repeat=count):
                triples = dict(zip(ids,labels))
                if not all(compatible(i,TRIPLES[triples[i]],j,TRIPLES[triples[j]])
                           for i,j in combinations(ids,2)):
                    continue
                assert count <= 2
                test = e
                for i,t in triples.items():
                    test &= ~(right[i][2] | right[i][3] | right[i][t])
                for j in set(H)-set(ids):
                    requests = []
                    for p in choices:
                        if len(p) >= 3 or not all(compatible(i,TRIPLES[t],j,p)
                                                  for i,t in triples.items()):
                            continue
                        need = len(p)-bool(p & {0,1,4,5})
                        assert need in (0,1)
                        if need:
                            opts = {u%2 for u in p if u >= 2}
                            assert opts
                            requests.append(opts)
                    if requests:
                        common = set.intersection(*requests)
                        offer = [min(common)] if common else [0,1]
                        test |= bits(table[j][t] for t in offer)
                assert not reaches(test, 13-2*count)
                states.append(tuple(triples.items()))
    assert len(states) == {"star":10, "path4":11, "path6":13}[name]
    print(name, "cap 12, rows and sites OK, joint traces", len(states),
          "double triples", [t for t in states if len(t) == 2])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    for key, entry in TABLES.items():
        check(key,*entry)
