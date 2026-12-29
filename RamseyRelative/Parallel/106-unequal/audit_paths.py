"""Independent path audit. Only input tables and graph bits are shared.

Build actual outputs on a universal test graph. Then enumerate all independent
site selections and score right residuals directly, without an offer rule.
"""
from itertools import combinations
from pathlib import Path
from paths import TABLES


def edge(graph, i, j):
    graph[i].add(j)
    graph[j].add(i)


def triangle_test(graph):
    for x, ns in graph.items():
        assert x not in ns
        for y in ns:
            assert x in graph[y] and ns.isdisjoint(graph[y])


def right_input(kind):
    matrix = Path(__file__).with_name("graph60.txt").read_text().splitlines()
    right = {200+i: {200+j for j,c in enumerate(row) if c == "1"}
             for i,row in enumerate(matrix)}
    if kind in ("star","path4"):
        right[208].remove(231)
        right[231].remove(208)
    triangle_test(right)
    return right


def make_output(kind, count, right, table, mates):
    # Left labels 0..9 are a0,b0,...,a4,b4. Labels 10..16 are anchors.
    left = {x:set() for x in range(17)}
    for x in range(0,10,2):
        edge(left,x,x+1)
    if kind == "path4":
        edge(left,0,8)
    if kind == "path6":
        edge(left,0,2)
        edge(left,1,8)
    for x in range(count):
        edge(left,0,10+x)
    # Realize every possible common retained neighbour of two labels.
    for i,j in combinations(range(17),2):
        if j not in left[i]:
            p = len(left)
            left[p] = set()
            edge(left,p,i)
            edge(left,p,j)
    triangle_test(left)

    ends = [200+v for row in table for v in row[:2]]
    y = [200+v for v in mates]
    assert len(set(ends+y)) == 17
    for i,v in enumerate(ends):
        assert right[v] & set(ends+y) == {ends[i ^ 1]}
    assert all(not right[v] & set(y) for v in y)
    old = (set(left)-set(range(10))) | (set(right)-set(ends))
    out = {i: ns & old for i,ns in (left | right).items() if i in old}

    def insert(x, ns):
        out[x] = set()
        for v in ns:
            edge(out,x,v)

    for j,v in enumerate(y):
        x = 10+j
        insert(400+j, (left[x] | right[v]) & old)
        edge(out,x,v)

    witnesses = []
    for i,(_,_,r,s) in enumerate(table):
        w,z = ({200+v for v in row} for row in (r,s))
        witnesses.extend([w,z])
        a,b = [left[v] & old for v in (2*i,2*i+1)]
        l,d = [right[v] & old for v in ends[2*i:2*i+2]]
        assert not w & z and (w|z) <= set(right)-set(ends)-l-d
        for row in (w,z):
            assert all(not row & right[v] for v in row)
        xw = {10+j for j,v in enumerate(y) if v in w}
        xz = {10+j for j,v in enumerate(y) if v in z}
        start = 300+6*i
        for k,ns in enumerate((a|w,b|z,l|xz,d|xw,a|l,b|d)):
            insert(start+k, ns)
        cycle = [0,2,3,1,4,5,0]
        for u,v in zip(cycle,cycle[1:]):
            edge(out,start+u,start+v)
        edge(out,start,start+1)
    for j in range(count):
        edge(out,400+j,300)
        edge(out,400+j,304)

    def connect(a,b,pairs):
        for u,v in pairs:
            edge(out,300+6*a+u,300+6*b+v)

    order = [1,2,3,4,0] if kind == "path6" else list(range(5))
    for a,b in combinations(order,2):
        if kind == "path4" and (a,b) == (0,4):
            continue
        if kind == "path6" and b == 0 and a in (1,4):
            continue
        connect(a,b,[(1,2),(2,0),(3,1)])
        if kind != "path6" or (a,b) != (1,4):
            connect(a,b,[(0,3)])
    if kind != "star":
        connect(0,4 if kind == "path4" else 1,
                [(0,0),(4,0),(0,4),(4,4),(3,1),(1,3)])
    if kind == "path6":
        connect(0,4,[(1,0),(5,0),(1,4),(5,4),(2,1),(0,3)])
    triangle_test(out)
    assert len(out) == len(left)+77
    # Any endpoint request forbids refilling a touching anchor.
    for i in range(10):
        for u in (300+6*(i//2)+i%2,304+6*(i//2)+i%2):
            for x in left[i] & set(range(10,17)):
                assert {x,390+x} <= out[u]
        redirect = 303+6*(i//2)-i%2
        assert all(10+j in out[redirect] for j,v in enumerate(y) if v in witnesses[i])
    return left, out, ends, witnesses


def selections(kind, right, left, out, ends, witnesses):
    # For each tuple of triples, record which ordinary right rows were
    # avoided and the largest right payment actually required.
    ledger = {}
    counts = [0]*6
    sites = set(range(300,330))

    def visit(pool, chosen):
        if pool:
            v = pool.pop()
            visit(pool-out[v], chosen | {v})
            visit(pool, chosen)
            return
        selected = set()
        triples = []
        missed = 0
        for i in range(5):
            p = {u-300-6*i for u in chosen if (u-300)//6 == i}
            for u in p & {0,1,4,5}:
                selected.add(2*i+u%2)
            for u in p & {2,3,4,5}:
                missed |= 1 << (2*i+u%2)
            if len(p) >= 3:
                t = 1 if 1 in p else 0
                assert p == {t,3-t,4+t}
                triples.append(2*i+t)
        assert all(not left[x] & selected for x in selected)
        counts[len(triples)] += 1
        scores = ledger.setdefault(tuple(triples), {})
        scores[missed] = max(scores.get(missed,0), len(chosen)-len(selected))

    visit(sites,set())
    assert not sum(counts[3:])
    exterior = set(right)-set(ends)
    hit = {v:sum(1 << i for i,x in enumerate(ends) if v in right[x]) for v in exterior}
    for triples, requests in ledger.items():
        allowed = exterior.copy()
        for t in triples:
            allowed -= witnesses[t]
        # Maintain maximum exterior size at each exact hit mask.
        sizes = [-100]*1024
        def grow(pool, size, mask):
            sizes[mask] = max(sizes[mask], size)
            while pool:
                x = pool.pop()
                grow(pool-right[x], size+1, mask | hit[x])
        grow(allowed,0,0)
        if not triples:
            # These are all exterior independent sets. Each pair with at
            # least one unhit row can give exactly one more input vertex.
            for mask, size in enumerate(sizes):
                assert size + sum((mask >> i & 3) != 3 for i in range(0,10,2)) <= 12
        # Take the maximum over all submasks of each allowed hit mask.
        for bit in range(10):
            for mask in range(1024):
                if mask & (1 << bit):
                    sizes[mask] = max(sizes[mask],sizes[mask ^ (1 << bit)])
        for missed, need in requests.items():
            assert sizes[1023 ^ missed] + need <= 12
    print(kind, "site selections by triple count", counts[:3],
          "row checks", sum(map(len,ledger.values())))


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization")
    for kind in ("star","path4","path6"):
        mates, table = TABLES[kind]
        right = right_input(kind)
        for count in range({"star":3, "path4":2, "path6":1}[kind]):
            result = make_output(kind, count, right, table, mates)
        # Sites and their demands are unchanged by the number of weak mates.
        selections(kind, right, *result)


if __name__ == "__main__":
    main()
