"""Checks for AdaptiveShores. No Ramsey table or graph census."""
from itertools import combinations
from random import Random
from record_splits import conflicts, e, pairs, safe, subsets

rng = Random(151)


def paint(q, edges, labels, drop):
    uses = {v: {i for i in labels if v == i or e(i, v) in edges}
            for v in q}
    rows = {v: set() for v in q if not (v in labels and v//2 in drop and v%2)}
    for v in rows:
        for i in {j//2 for j in uses[v]}:
            color = (1 if i in drop else 2) if v in labels else int(2*i not in uses[v])
            rows[v].add((i, color))
    for v, w in edges:
        if v in rows and w in rows:
            assert not rows[v] & rows[w]
    return uses, rows


def bipartite(v, g):
    colors = {}
    for start in v:
        if start in colors:
            continue
        colors[start] = 0
        stack = [start]
        while stack:
            x = stack.pop()
            for y in v-{x}:
                if e(x, y) not in g:
                    continue
                if y not in colors:
                    colors[y] = 1-colors[x]
                    stack.append(y)
                elif colors[y] == colors[x]:
                    return False
    return True


def templates():
    pentagons = checks = 0
    for _ in range(100):
        v = set(range(rng.randrange(5,11)))
        edges = set()
        order = list(pairs(v))
        rng.shuffle(order)
        for pair in order:
            x,y = pair
            if rng.random() < .48 and not any(
                    e(x,z) in edges and e(y,z) in edges for z in v-pair):
                edges.add(pair)
        l = max((j for j in subsets(v) if safe(j, edges)), key=len)
        if len(l)%2:
            continue
        perm = dict(zip(list(l)+list(v-l), sorted(v)))
        edges = {e(perm[x],perm[y]) for x,y in edges}
        labels = set(range(len(l)))
        rec = set(range(len(l)//2))
        for drop in subsets(rec):
            uses, rows = paint(v, edges, labels, drop)
            for j in subsets(set(rows)):
                if safe(j, edges):
                    assert len(j) <= len(set().union(*(uses[s] for s in j)))
                    checks += 1
        for i in rec:
            x,y = [{z for z in v-{l} if e(l,z) in edges} for l in (2*i,2*i+1)]
            odd = bool(x & y) and any(e(a,b) in edges for a in x-y for b in y-x)
            pentagons += odd
            assert odd != bipartite(x | y | {2*i,2*i+1}, edges)
    assert pentagons
    return checks, pentagons


def control(r, h):
    g = set()
    opened, a, b = set(), {}, {}
    ha = {'a'+str(j) for j in range(h)}
    hb = {'b'+str(j) for j in range(h)}
    def join(s, t):
        g.update(e(x,y) for x in s for y in t)
    join(ha,hb)
    w = ha | hb
    for i in range(r):
        u,x,y,v = [f'{i}{c}' for c in 'uxyv']
        a[i], b[i] = {u,y}, {x,v}
        opened |= a[i] | b[i]
        g.update([e(u,x),e(x,y),e(y,v)])
        p,s,q = [(i,j) for j in range(3)]
        w.update([p,s,q])
        g.add(e(p,s))
        join({p,s},a[i] | hb)
        join({q}, b[i] | ha)
        join(ha,a[i])
        join(hb,b[i])
    leaves = {x: ('leaf',x) for x in w}
    g.update(e(x,y) for x,y in leaves.items())
    w |= set(leaves.values())
    f = conflicts(opened | w, g)
    top = set(leaves.values()) | {f'{i}{c}' for i in range(r) for c in 'uv'}
    assert safe(top, g) and 2*len(top) == len(w | opened)
    assert all(e(x,y) in f for x,y in leaves.items())
    assert all(e(f'{i}{c}',f'{i}{d}') in f for i in range(r)
               for c,d in ['ux','xy','yv'])
    assert {c for c in f if len(c)==3} == {
        frozenset(((i,0),(i,1),z)) for i in range(r) for z in a[i] | hb}
    return g,f,w,opened,a,b,ha,hb,leaves


def physical():
    checks = 0
    # Disjoint pentagons with maximum labels paired inside each cycle.
    # Exterior singleton classes represent the two common sets for selection
    # tests. Check larger classes separately for structural and matching facts.
    control(3, 25)
    r = 2
    g,f,w,opened,a,b,ha,hb,leaves = control(r, 1)
    q = set(range(5*r))
    labels = set(range(2*r))
    edges = set()
    for i in range(r):
        cycle = [2*i,4+3*i,2*i+1,5+3*i,6+3*i]
        edges.update(e(x,y) for x,y in zip(cycle, cycle[1:]+cycle[:1]))
    # Leaves never block returns, so test every restriction without leaves.
    old = w-set(leaves.values())
    for drop in subsets(set(range(r))):
        uses, rows = paint(q,edges,labels,drop)
        new = {c for c in g if c <= w} | {c for c in edges if c <= set(rows)}
        new.update(e(v,x) for v in rows for x in rows[v])
        out = conflicts(w | set(rows), new)
        assert all(c in out for c in edges if c <= set(rows))
        assert all(e(v,x) in out for v in rows for x in rows[v])
        assert all(safe({v,x},out) for v in rows for x in ha | hb)
        for s in subsets(old):
            if not safe(s,out):
                continue
            assert safe(s,f)
            choice = {}
            for i in range(r):
                opts = [d for d in (a[i],b[i]) if safe(s|d,f)]
                assert bool(opts) == (not {(i,j) for j in range(3)} <= s)
                if opts:
                    choice[i] = opts[0]
            passed = {v for v in rows if not s & rows[v]}
            for j in subsets(passed):
                if not safe(j,edges):
                    continue
                touched = {l//2 for v in j for l in uses[v]}
                ret = set().union(*(choice[i] for i in touched))
                assert len(ret) >= len(j) and safe(s | ret, f)
                checks += 1
    return checks


def expensive():
    r, b = 2, 3
    g, _, w, opened, _, _, ha, hb, leaves = control(r, r*b)
    core = w-set(leaves.values())
    copies = {x: ({(x,j) for j in range(b)} if isinstance(x,tuple)
                  else {x}) for x in core | opened}
    old = set().union(*(copies[x] for x in core))
    graph = {e(a,c) for x,y in g if x in copies and y in copies
             for a in copies[x] for c in copies[y]}
    bad = conflicts(old | opened, graph)
    checks = 0
    for h in (1,2):
        # Worst case deletion for a given pattern of missing classes.
        classes = [(i,k) for i in range(r) for k in range(3)]
        for lost in subsets(classes):
            if len(lost) >= h:
                continue
            for tips in range(1,len(hb)+1):
                remaining = old-set().union(*(copies[x] for x in lost))
                remaining -= set(sorted(hb)[tips:])
                intrinsic = conflicts(remaining, graph)
                i = next(i for i in range(h) if all((i,k) not in lost for k in range(3)))
                triple = {((i,k),0) for k in range(3)}
                assert safe(triple,intrinsic)
                assert all(not safe(triple | {f'{i}{x}'},bad) for x in 'uxyv')
                checks += 1
    return checks


if __name__ == "__main__":
    print("independent sets, odd user graphs:", templates())
    print("physical joint returns:", physical())
    print("surviving private triples:", expensive())
