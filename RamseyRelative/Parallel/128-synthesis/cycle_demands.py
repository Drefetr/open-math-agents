"""Local checks for CycleDemands.md. No Ramsey tables."""
from itertools import product
from random import Random
from boundary_forests import matching
from cut_rewiring import powers


def route(rows, feasible):
    # Independent direct solver. The state remembers the first departure.
    states = set(rows[0])
    for i,row in enumerate(rows[1:],1):
        states = {(s,b) for s,t in states for a,b in row if feasible(i,t,a)}
    return any(feasible(0,t,s) for s,t in states)


def certificate(rows):
    m = len(rows)
    for i,row in enumerate(rows):
        if len(row)!=1:
            continue
        end,start = next(iter(row))
        states = {start}
        for j in range(1,m):
            r = rows[(i+j)%m]
            states = {y for x in states for _,y in r if all(a==x or b==y for a,b in r)}
        if end in states:
            return 'forced'
    outgoing = [{a for a,b in r} for r in rows]
    if all(len(r)==2 and len(outgoing[i])==2 and
           {b for a,b in r}==outgoing[(i+1)%m] for i,r in enumerate(rows)):
        first = t = next(iter(outgoing[0]))
        for i,r in enumerate(rows):
            y = dict(r)[t]
            t, = outgoing[(i+1)%m]-{y}
        if t!=first:
            return 'twist'
    return 'routes'


def check(rows, branches):
    # Branches are already reduced to the lists of available root ports.
    def free(i,ban):
        return matching([s-ban for s in branches[i]])==len(branches[i])
    m = len(rows)
    assert all(free(i,set()) for i in range(m))
    classes = []
    for i,r in enumerate(rows):
        live = {x for x,y in r}|{y for x,y in rows[i-1]}
        live = {x for x in live if free(i,{x})}
        c = {x:min(y for y in live if y==x or not free(i,{x,y})) for x in live}
        assert all((c[x]!=c[y])==(x!=y and free(i,{x,y})) for x,y in product(live,repeat=2))
        classes.append(c)
    reduced = [{(classes[i][x],classes[(i+1)%m][y]) for x,y in r
                if x in classes[i] and y in classes[(i+1)%m]} for i,r in enumerate(rows)]
    # Test one-lap open walks: these are required by the order bounds.
    for i in range(m):
        states = {y for x,y in reduced[i]}
        for j in range(1,m):
            states = {y for x,y in reduced[(i+j)%m] if states-{x}}
        if not states:
            return 'open failure'
    status = certificate(reduced)
    assert (status=='routes')==route(rows,lambda i,x,y:x!=y and free(i,{x,y}))
    return status


def site_check(m):
    labels = set(range(m))
    edges = {frozenset((i,(i+1)%m)) for i in labels}
    links = edges|{frozenset((m+i,(i-1)%m)) for i in labels}
    req = {i:{i} for i in labels}
    req.update({m+i:{i,(i+1)%m} for i in labels})
    for s in powers(range(2*m)):
        if not any(e<=s for e in links):
            assert len(set().union(*(req[i] for i in s)))>=len(s)


if __name__=='__main__':
    rng = Random(151)
    for m in (4,5,6):
        site_check(m)
    for m in range(4,16):
        empty = [[] for i in range(m)]
        twist = [{(0,0),(1,1)} for i in range(m)]
        if m%2==0:
            twist[0] = {(1,0),(0,1)}
        assert check(twist,empty)=='twist'
        forced = [{(0,0)}]+[{(0,1),(1,0)} for i in range(m-1)]
        assert check(forced,empty)=='forced'
        # Each attached leaf demands port 2. Any additional choice that
        # uses that port must disappear before testing the cycle.
        for rows,status in [(forced,'forced'),(twist,'twist')]:
            padded = [r | {(2,0),(1,2)} for r in rows]
            assert check(padded,[[{2}] for i in range(m)])==status
        # Two physical choices collapse to each of the two class values.
        expanded = [{(2*x+i,2*y+j) for x,y in r for i,j in product(range(2),repeat=2)}
                    for r in twist]
        assert check(expanded,[[{0,1},{2,3}] for i in range(m)])=='twist'
    hist = {}
    for _ in range(500):
        m = rng.randrange(4,10)
        branches = [[{0,1}] if rng.randrange(2) else [] for i in range(m)]
        rows = [set(rng.sample(list(product(range(3),repeat=2)),rng.randint(1,5)))
                for i in range(m)]
        k = check(rows,branches)
        hist[k] = hist.get(k,0)+1
    print('random controls',hist)
