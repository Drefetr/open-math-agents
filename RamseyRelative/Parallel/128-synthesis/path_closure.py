"""Local controls for PathClosure.md. Run with assertions enabled."""
from itertools import combinations
from cut_rewiring import conflicts, edge, safe


def check(v,g,paths,x,extra=frozenset()):
    labels = set().union(*paths)
    assert len(labels)==sum(map(len,paths)) and not x&labels
    assert not any(f<=labels for f in g)
    original = set(safe(v,g))
    cap = max(map(len,original))
    old = v-labels-x
    def row(s):
        return {t for t in old if any(edge(i,t) in g for i in s)}
    out = {f for f in g if f<=old}
    requests = {}
    closings = set()
    for path in paths:
        groups = [{path[0]}]+[set(p) for p in zip(path,path[1:])]+[{path[-1]}]
        start = -len(requests)-1
        for r in groups:
            requests[-len(requests)-1] = r
        closings.add(edge(start,-len(requests)))
    out |= closings
    base = set(requests)
    gain = cap-max(len(t) for t in original if not x&t and extra<=t) if extra else 0
    for _ in range(gain):
        requests[-len(requests)-1] = extra
    for site,r in requests.items():
        j = row(r)
        assert frozenset(j) in original
        assert not any(edge(u,t) in conflicts(v,g) and any(edge(t,w) in g for w in j)
                       for u in r for t in j)
        out |= {edge(site,t) for t in j}
    u = old|set(requests)
    assert len(u)-len(v)==len(paths)-len(x)+gain
    assert not any(all(edge(*p) in out for p in combinations(s,2)) for s in combinations(u,4))
    assert closings<=conflicts(u,out)
    output = safe(u,out)
    for t in output:
        d = set().union(*(requests[i] for i in t&base))
        restored = (t&old)|d
        assert len(d)>=len(t&base)
        if t-old-base:
            restored |= extra
        assert frozenset(restored) in original and len(t)<=cap
    return cap,max(map(len,output)),len(u)-len(v)


def cycle(n):
    return {edge(i,(i+1)%n) for i in range(n)}


if __name__=="__main__":
    assert all(min(j-i,7-j+i)<=3 for i,j in combinations(range(7),2))
    print("cycle",check(set(range(7)),cycle(7),[[0,2,4]],set()))
    # Two paths whose ends all share a single neighbour. Pay for it once.
    g = {edge(i,4) for i in range(4)}
    print("shared",check(set(range(5)),g,[[0,1],[2,3]],{4}))
    # Consecutive rows share a tip. The triangle at 0 supplies a marked row.
    g = {edge(i,j) for i,j in [(0,3),(3,1),(1,4),(4,2),(0,5),(0,6),(5,6)]}
    print("marked",check(set(range(7)),g,[[0,1,2]],set(),{0}))
    # Delete a tip on an edge inside a row. Its label is also a tip.
    g |= {edge(7,5),edge(7,6)}
    print("paid",check(set(range(8)),g,[[0,1,2]],{7},{0}))
    # A cross edge 2-3 really loses its sole tip 6 on the preliminary
    # deletion, then gains a new tip in the joint row. Both labels are marked.
    g = {edge(i,j) for tri in [(0,2,4),(1,3,5),(2,3,6)]
         for i,j in combinations(tri,2)}
    assert edge(2,3) not in conflicts(set(range(7)),g)
    assert edge(2,3) in conflicts(set(range(6)),{e for e in g if 6 not in e})
    print("sole tip",check(set(range(7)),g,[[0,1]],{6}))
