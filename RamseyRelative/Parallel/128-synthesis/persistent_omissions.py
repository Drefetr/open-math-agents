"""Exact weighted order controls and an abstract schedule for PersistentOmissions."""
from fractions import Fraction as F
from itertools import combinations, permutations
from boundary_forests import matching
from cut_rewiring import edge, conflicts, safe


def audit(t, triangles, records):
    g = {edge(x,y) for tri in triangles for x,y in combinations(tri,2)}
    v = set().union(*g)
    bad = conflicts(v,g)
    assert bad==set(map(frozenset,triangles))
    sets = safe(v,g)
    assert max(map(len,sets))==len(t) and t in sets
    assert all(s in sets and len(s)==len(t) for s in records)
    y = set.union(*records)-t
    loss = max(0,len(t-set.intersection(*records))-len(y))
    costs = {}
    for j,s in enumerate(records):
        for x in y&s:
            rows = [{z for z in s&t if {x,w,z} in bad}
                    for w in (t|y)-s if any({x,w}<=u for u in records)]
            costs[x,j] = matching(rows)
    pairs = [e for e in g if e<=y and any(e<=s for s in records)]
    for weights in ([1]*len(records), list(range(1,len(records)+1))):
        mass = lambda pred:sum(w for s,w in zip(records,weights) if pred(s))
        base = sum(F(mass(lambda s:x in s and z not in s),mass(lambda s:x in s))
                   for x in y for z in t if edge(x,z) in g)
        mean = sum(F(w*costs[x,j],mass(lambda s:x in s))
                   for j,(s,w) in enumerate(zip(records,weights)) for x in y&s)
        yy = 0
        for e in pairs:
            x,z = e
            together = mass(lambda s:e<=s)
            yy += 1-F(together,mass(lambda s:x in s))-F(together,mass(lambda s:z in s))+F(together,mass(lambda s:e&s))
        totals = [F(0)]*4
        for order in permutations(range(len(records))):
            prob = F(1)
            left = sum(weights)
            for j in order:
                prob *= F(weights[j],left)
                left -= weights[j]
            first = {x:next(h for h,j in enumerate(order) if x in records[j]) for x in y}
            paid = sum(costs[x,order[first[x]]] for x in y)
            omissions = sum(edge(x,z) in g for x in y for z in t-records[order[first[x]]])
            separate = sum(max(first[x] for x in e)<next(h for h,j in enumerate(order) if e<=records[j])
                           for e in pairs)
            assert paid>=loss and omissions+separate>=loss
            totals = [a+prob*b for a,b in zip(totals,(1,paid,omissions,separate))]
        assert totals==[1,mean,base,yy]
    b = y.copy()
    while b:
        drop = next((s&b for j,s in enumerate(records) if s&b and
                     2*len(y)*sum(costs[x,j] for x in s&b)<loss*len(s&b)),None)
        if not drop:
            break
        b -= drop
    assert 2*len(b)*max(costs.values())>=loss
    return loss,yy,len(b)


def schedule(m):
    # Only the combinatorics of ordered charges, no graph extremality assumed.
    rows = set(range(m))
    cols = set(range(m,2*m))
    events = [[(i,2*m+i) for i in rows]] + [[(i,j)] for i in rows for j in cols]
    tip = {p:3*m+j for j,p in enumerate(sum(events,[]))}
    t = set(tip.values())
    states = [(t-{tip[p] for p in step})|set().union(*step) for step in events]
    early = [set() for _ in events]
    for h,step in enumerate(events):
        assert len(set().union(*step))==2*len(step)
        for i,j in step:
            assert all(tip[i,j] in s and not {i,j}<=s for s in states[:h])
            times = [a for a,e in enumerate(events) if any(x==i for x,w in e)]
            if h in times[:len(times)//2]:
                early[h].add(i)
    h = max(range(len(events)),key=lambda h:len(early[h]))
    future = {i:{j for step in events[h+1:] for x,j in step if x==i} for i in early[h]}
    group = max(combinations(early[h],m//2),key=lambda r:len(set.intersection(*(future[i] for i in r))))
    common = set.intersection(*(future[i] for i in group))
    assert common==cols
    assert all(i in states[h] and w not in states[h] and tip[i,w] in states[h]
               for i in group for w in common)
    for s in states:
        assert len(states[h]-s)>=len(set(group)-s)+len(set(group)&s)*len(common&s)
    return len(group),len(common)


if __name__=='__main__':
    print(audit({0,1},[(0,1,2)],[{0,2},{1,2},{0,2}]))
    print(audit({0,1,2,3},[(0,4,5),(1,4,5),(1,2,4),(1,3,5)],
                [{0,2,3,4},{0,2,3,5},{2,3,4,5}]))
    print('abstract rectangle',schedule(8))
