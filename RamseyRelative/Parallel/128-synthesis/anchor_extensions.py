"""Direct graph checks of AnchorExtensions, including the projection converse."""
from itertools import combinations
from random import Random

from repeated_opening import links, rank, safe


def sets(V):
    for k in range(len(V)+1):
        for A in combinations(V, k):
            yield set(A)


def check(H, old_edges, groups, labels, Q, edges, requests):
    graph = links(old_edges, H)
    adj = {v: {x for x in H if frozenset((x,v)) in graph} for v in H}
    z = {v: ('copy'+v if isinstance(v, str) else 20+v) for block in labels for v in block}
    far = {v: {w for w in (D | P)-{v} if not adj[v] & adj[w]}
           for D,P in zip(groups,labels) for v in P}
    new_edges = list(old_edges)+edges
    for v in z:
        new_edges.extend((z[v], w) for w in adj[v] | far[v])
    base = H | set(z.values())
    enlarged = [D | P for D,P in zip(groups,labels)]
    prior = links(new_edges, base)
    for q in Q:
        for i in requests[q]:
            new_edges.extend((q, w) for w in enlarged[i])
    all_vertices = base | Q
    full = links(new_edges, all_vertices)
    assert all(frozenset(pair) not in full for tips in full.values()
               for pair in combinations(tips, 2))
    options = []
    for I in sets(Q):
        if not any(set(e) <= I for e in edges):
            options.append((I, set().union(*(requests[q] for q in I))))
    projected = credit = 0
    for T in sets(H):
        assert safe(T, graph) == safe(T, full)
        if not safe(T, graph):
            continue
        U = {i for i,D in enumerate(groups) if not T & D}
        counts = [sum(not T & far[v] for v in T & P) for P in labels]
        credit = max(credit, len(T)+sum(max(n, int(i in U)) for i,n in enumerate(counts)))
        for I, J in options:
            if J <= U:
                projected = max(projected, len(T)+len(I)+sum(
                    n for i,n in enumerate(counts) if i not in J))
    actual = rank(full, all_vertices)
    assert projected == actual
    assert credit == max(len(A)+sum(not A & D for D in enlarged)
                         for A in sets(base) if safe(A, prior))
    return actual, credit


def run():
    H = set('eabgfdvysw')
    E = ['ea','ab','bg','gf','fd','vy','yd','ys','vw','vg']
    G = links(E,H)
    assert rank(G,H) == 5
    assert all(safe(set(T), G) for T in ['agdws','ebfws'])
    assert check(H,E,[set('de')],[{'v'}],{'q'},[],{'q':{0}}) == (5,5)
    rng = Random(31)
    for i in range(42):
        E = [(4,5)] + [(x,y) for x in range(4) for y in (4,5)
                       if rng.random() < .5]
        if i % 3 == 0:
            check(set(range(6)),E,[{0}],[{1,2,3}],{6},[],{6:{0}})
        elif i % 3 == 1:
            check(set(range(6)),E,[{0},{1}],[{2},{3}],{6,7,8},
                  [(7,8)],{6:{0,1},7:{1},8:{0}})
        else:
            # Two separate anchor edges allow a contact to the other group.
            E = [e for e in E if e != (2,5)]
            check(set(range(6)),E+[(2,1)],[{0},{1}],[{2},{3}],{6,7},
                  [],{6:{0},7:{1}})
    print("42 template and credit comparisons plus the essential-contact control passed.")


if __name__ == "__main__":
    run()
