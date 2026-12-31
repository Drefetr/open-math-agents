"""Exact local checks for PathPayments.md."""
from itertools import product
from cut_rewiring import edge, powers, conflicts, rank


def cycle(n):
    return {edge(i,(i+1)%n) for i in range(n)}


def free(s,g):
    return not any(e <= s for e in g)


def check(q,arcs):
    # A distinct trigger of each polarity at every variable.
    v = set().union(*q)
    m = len(v)
    y = {i+m for i in v}
    o = v | y
    adj = {i:{j for j in v if edge(i,j) in q} for i in v}
    reach = {i:{i} for i in v}
    for _ in v:
        for i,j in arcs:
            reach[i] |= reach[j]
    rows = {i:{i} | {m+b for a in adj[i] for b in reach[a]} for i in v}
    assert all(free(s,q) for s in rows.values())
    assert all(not rows[i] & rows[j] for i,j in q)
    independent = [t for t in powers(v) if free(t,q)]
    cap = max(map(len,independent))
    states = 0
    for s in powers(o):
        if not free(s,q):
            continue
        a = s & v
        b = {j-m for j in s & y}
        paid = {i for i in a if reach[i] & b}
        available = [t for t in independent if all(not rows[i]&s for i in t)]
        assert all(not (t&paid) and free(t|paid,q) for t in available)
        # Directly compute the fewest omitted variables, no path theorem.
        loss = m
        for values in product((-1,0,1), repeat=m):
            if any(values[i]==0 for i in a) or any(values[i]==1 for i in b):
                continue
            if any(values[i]==1 and values[j]==0 for i,j in arcs):
                continue
            loss = min(loss,values.count(-1))
        assert loss <= len(paid)
        assert loss+max(map(len,available)) <= cap
        states += 1
    print(m, "variables,", len(arcs), "arcs,", states, "simultaneous selections")


def matching_test():
    # One matched edge, one isolated site paid on the sink side, and one
    # omitted index. Both sides of the last index contain an edge.
    x = [{0},{1},{2,3},{4,5}]
    y = [{6},{7},{8},{9,10}]
    h = {edge(0,1),edge(2,3),edge(4,5),edge(9,10)}
    rows = [x[0]|y[1],x[1]|y[0],y[2]]
    assert all(free(row,h) for row in rows) and not rows[0]&rows[1]
    q = {edge(0,1)}
    peak = 0
    for s in powers(range(11)):
        if not free(s,h):
            continue
        loss = sum(bool(s & a and s & b) for a,b in zip(x,y))
        available = {i for i,row in enumerate(rows) if not row & s}
        score = loss + max(len(t) for t in powers(available) if free(t,q))
        peak = max(peak, score)
    assert peak == 4-1
    print("matching test with one omitted site verified")


def family(m,t):
    q = cycle(m)
    sites = set(range(m))
    u = set(range(m,2*m))
    v = set(range(2*m,3*m))
    x = {i:{3*m+t*i+j for j in range(t)} for i in sites}
    y = {i:{a+m*t for a in x[i]} for i in sites}
    z = {i:{a+2*m*t for a in x[i]} for i in sites}
    o = set(range(3*m,3*m+3*m*t))
    base = {edge(a,a+2*m*t) for i in sites for a in x[i]} | {edge(a,a+m*t) for i in sites for a in y[i]}
    old = base | {edge(i+m,i+2*m) for i in sites}
    old |= {edge(i+m,a) for i in sites for a in x[i]}
    old |= {edge(i+2*m,a) for i in sites for a in y[i]}
    h = base | {edge(a,b) for i,j in q for a in x[i] for b in x[j]}
    out = h | q | {edge(i,a) for i in sites for a in x[i]}
    out |= {edge(i,a) for i in sites for j in sites if edge(i,j) in q for a in y[j]}
    assert conflicts(o|u|v,old)==old and conflicts(o|sites,out)==out
    required = {edge(a,b) for i in sites for a in x[i] for b in y[i]}
    tri = {e for e in conflicts(o,base|required) if len(e)==3}
    assert len(tri)==m*t and set().union(*tri)==o
    if t==1 and m==4:
        assert rank(o,base)==2*m
        assert rank(o|sites,out)==m+rank(sites,q)
    print(m,t,"component count and width verified")


if __name__ == "__main__":
    check(cycle(5),set())
    check(cycle(4),{(0,2),(2,0),(1,3)})
    matching_test()
    family(4,1)
    family(5,4)
