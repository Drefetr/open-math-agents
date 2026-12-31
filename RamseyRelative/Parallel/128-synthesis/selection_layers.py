"""Small structural tests of SelectionLayers.md. No search over Ramsey orders."""
from functools import lru_cache
from random import Random
from cut_rewiring import powers, edge, conflicts, rank


def cover(records):
    @lru_cache(None)
    def solve(fs):
        if not fs:
            return 0
        return 1 + min(solve(frozenset(f for f in fs if x not in f))
                       for x in min(fs,key=len))
    return solve(frozenset(records))


def pack(rows, layers=1):
    # One occurrence per colour, disjoint inside each layer. Skip is allowed.
    @lru_cache(None)
    def solve(i, used):
        if i == len(rows):
            return 0
        best = solve(i+1,used)
        for j in range(layers):
            for f in rows[i]:
                if used[j].isdisjoint(f):
                    next_used = used[:j]+(used[j] | f,)+used[j+1:]
                    best = max(best,1+solve(i+1,next_used))
                    if best == len(rows)-i:
                        return best
        return best
    return solve(0,(frozenset(),)*layers)


def index(fs,ordinary):
    t = cover(fs)
    m = pack([[f] for f in set(fs)])
    return max((t+2)//3,(m+1)//2,(t+1)//2 if ordinary else 0)


def check_lists(rows,ordinary):
    p = len(rows)
    cost = p
    bounds = [p]*3
    for a in powers(range(p)):
        fs = [e for i in a for e in rows[i]]
        cost = min(cost,p-len(a)+cover(fs))
        b = index(fs,ordinary)
        for k in range(1,4):
            bounds[k-1] = min(bounds[k-1],p-len(a)+k*b)
    actual = [pack(rows,k) for k in range(1,4)]
    assert all(x >= y for x,y in zip(actual,bounds))
    assert actual[2] >= cost
    if ordinary:
        assert actual[1] >= cost
    return actual


def control():
    pool = set('ab')
    top = set('1234w')
    v = pool | top | {'z'}
    g = {edge(i,j) for i,j in ('12','23','34','b2','b3','zw')}
    g.update(edge(i,j) for i in 'az' for j in '1234')
    assert rank(v,g) == len(top)
    bad = conflicts(v,g)
    remaining = conflicts(v-pool,{e for e in g if e.isdisjoint(pool)})
    assert all(not e <= top for e in remaining)
    rows = [[e-{i} for e in bad if i in e and e-{i} <= top] for i in 'ab']
    assert check_lists(rows,True) == [1,2,2]
    assert all(f | {'z'} in remaining for row in rows for f in row)


def shared_tip(n):
    g = {edge('z','w')}
    pool, top = set(), {'w'}
    for i in range(n):
        path = [(i,j) for j in range(4)]
        a,b = (i,'a'),(i,'b')
        pool.update([a,b])
        top.update(path)
        g.update(edge(x,y) for x,y in zip(path,path[1:]))
        g.update(edge(u,x) for u in (a,'z') for x in path)
        g.update(edge(b,x) for x in path[1:3])
    h = {f for f in g if not f & pool}
    assert all(not f <= top for f in conflicts(top | {'z'},h))
    after = conflicts(top,{f for f in h if 'z' not in f})
    assert cover(after) == 2*n
    bad = conflicts(top | pool | {'z'},g)
    rows = [[(f-{i}) | {'z'} for f in bad if i in f and f <= top | {i}]
            for i in pool]
    assert all(rows) and cover(set().union(*rows)) == 1
    assert pack(rows,5) == min(5,2*n)


def trim(rng,p,h):
    # Distinct boards use fresh endpoints and private tips. Each retained
    # colour has a single record, assigned to one of three matching groups.
    m = p-h
    boards = []
    universe = set()
    for j in range(6):
        row = {}
        labels = rng.sample(range(p),m)
        ends = [(j,i) for i in range(2*((m+2)//3))]
        tips = set()
        for k in range(3):
            rng.shuffle(ends)
            for i,c in enumerate(labels[k::3]):
                f = frozenset(ends[2*i:2*i+rng.choice((1,2))])
                row[c] = f
                if len(f)==2:
                    tips.add((j,'tip',rng.randrange(m)))
        reserved = set().union(*row.values()) | tips
        assert len(reserved) <= 3*m and not universe & reserved
        universe.update(reserved)
        boards.append(row)
    for a in powers(range(p)):
        bound = 0
        for row in boards:
            fs = [row[i] for i in a if i in row]
            nu = pack([[f] for f in fs])
            assert 3*nu >= len(a)-h
            bound += (nu+1)//2
        assert bound >= len(a)-h
    assert pack([[r[i] for r in boards if i in r] for i in range(p)]) >= m


if __name__ == '__main__':
    control()
    shared_tip(3)
    rng = Random(151)
    for n in (4,5,7):
        fs = [edge(i,(i+1)%n) for i in range(n)] + [frozenset([i]) for i in range(n)]
        for _ in range(20):
            check_lists([rng.sample(fs,rng.randint(0,3)) for _ in range(5)],True)
    for _ in range(20):
        fs = [edge(i,j) for i in range(5) for j in range(i)]
        check_lists([rng.sample(fs,rng.randint(0,3)) for _ in range(5)],False)
    for p in (3,5,7):
        for h in range(p):
            trim(rng,p,h)
    print('Path and shared-tip controls passed, 80 list systems, 15 six-board runs.')
