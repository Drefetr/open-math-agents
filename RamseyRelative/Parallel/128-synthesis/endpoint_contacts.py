"""Check both contact rules on the icosahedral module using original witnesses."""
from itertools import product
from cut_rewiring import safe, powers, edge
from forced_shores import V, edges, neighbours


def contacts(e, w, t):
    i, x = e
    return (w-e-t) & (neighbours(i) | neighbours(x))


def union_min(families):
    # Retain inclusion-minimal unions. All choices are on the same graph.
    live = {frozenset()}
    for family in families:
        options = {a | b for a in live for b in family}
        live = {a for a in options if not any(b < a for b in options)}
    return min(map(len, live))


def check():
    old = safe(V, edges)
    c = max(map(len, old))
    assert c == 6
    excess = {e: [w for w in safe(V, edges-{e}) if len(w) == c+1]
              for e in edges}
    for e, family in excess.items():
        assert family
        for w in family:
            assert e <= w and all(w-{i} in old for i in e)
    top = frozenset([2, 4, 6, 7, 9, 11])
    assert top in old
    seen = set()
    for t in (s for s in old if len(s) == c):
        outside = {e for e in edges if not e & t}
        cost = {e:min(len(contacts(e,w,t)) for w in excess[e]) for e in outside}
        if t == top:
            assert {e:k for e,k in cost.items() if k} == {edge(0,1):1}
            assert min(len(w-edge(0,1)-t) for w in excess[edge(0,1)]) == 1
        prices = {}
        for e in sorted(outside, key=cost.get, reverse=True):
            if not e & prices.keys():
                prices.update(dict.fromkeys(e,cost[e]))
        assert all(sum(prices.get(v,0) for v in e) >= cost[e] for e in outside)
        for p in powers(outside):
            endpoints = frozenset().union(*p)
            if len(endpoints) != 2*len(p) or any(e <= endpoints for e in outside-p):
                continue
            b = max(sum(bool(neighbours(y)&e) for e in p) for y in V)
            for orientation in product(*p):
                labels = frozenset(orientation)
                q = union_min([{w-e-t-labels for w in excess[e]} for e in p])
                assert sum(cost[e] for e in p) <= b*q
            for e in p:
                for w in excess[e]:
                    assert not contacts(e,w,t) & endpoints
            seen.add(('matching',len(p)))
        requests = {i:[{(w-{x}-t)&neighbours(i) for w in excess[edge(i,x)]}
                       for x in neighbours(i)] for i in V-t}
        d = {i:union_min(requests[i]) for i in requests}
        for i in d:
            if not d[i]:
                assert all(neighbours(x)&neighbours(i)&t for x in neighbours(i))
        for labels in powers(V-t):
            if any(e <= labels for e in outside):
                continue
            q = union_min([{w-{x}-t-labels for w in excess[edge(i,x)]}
                           for i in labels for x in neighbours(i)])
            b = max(len(labels&neighbours(y)) for y in V)
            assert sum(d[i] for i in labels) <= b*q
            seen.add(('labels',len(labels)))
    print('Contact tests passed', sorted(seen))


if __name__ == '__main__':
    check()
