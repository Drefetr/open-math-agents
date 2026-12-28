"""Direct graph checks and independent contact checks for Lift.md."""

from search import BARE, LINK, SPOKES, W, E, v, p, mask, selected


def assignments(m, h, d):
    assert m >= max(2, h*d, 2*d+2) and m & (m-1) == 0
    # The first t nonzero forms and the first floor(m/h) consecutive
    # contacts for each additional vertex, then the next such group.
    t = m-1-d
    columns = [[(i & j).bit_count() & 1
                for i in range(m)] for j in range(1, t+1)]
    if h:
        columns.append([i//(m//h) if i < h*(m//h) else -1 for i in range(m)])
    return columns


def coverage(m, h, d):
    columns = assignments(m, h, d)
    sizes = [2]*(m-1-d) + ([h] if h else [])
    ranks = [1]*(m-1-d) + ([d] if h else [])
    reaches = [[mask(i for i,entry in enumerate(col) if entry == j)
                for j in range(size)] for col,size in zip(columns,sizes)]
    for u in range(1,1 << m):
        assert sum(r for r,groups in zip(ranks,reaches)
                   if all(u & g for g in groups)) >= u.bit_count()-1
    print('Coverage m,h,d,subsets',m,h,d,(1 << m)-1)


def adjacency(n, edges):
    g = [0]*n
    for x,y in edges:
        assert 0 <= x < y < n
        g[x] |= 1 << y
        g[y] |= 1 << x
    return g


def independent(g, s):
    while s:
        i = s & -s
        if g[i.bit_length()-1] & s:
            return False
        s -= i
    return True


def enumerate_independent(g, ground):
    # Branch on the least available vertex. Generate each set once.
    if not ground:
        yield 0
        return
    i = ground & -ground
    rest = ground-i
    yield from enumerate_independent(g,rest)
    for a in enumerate_independent(g,rest & ~g[i.bit_length()-1]):
        yield a | i


def lifted(m):
    # Substitute the first guard by m copies, using m-1 binary edges.
    # Keep vertex 14 as the first copy. No labels of old vertices change.
    X = [14]+list(range(22,22+m-1))
    start = 22+m-1
    n = start+2*(m-1)
    bare = set(BARE)
    for i,j in BARE:
        if 14 in (i,j):
            other = i if j==14 else j
            bare.update(tuple(sorted((x,other))) for x in X[1:])
    for j,column in enumerate(assignments(m,0,0)):
        z = start+2*j
        bare.add((z,z+1))
        for x,a in zip(X,column):
            bare.add((x,z+a))
    host = bare | set(LINK+SPOKES)
    G = adjacency(n,host)
    assert all(bool(G[i]&G[j]) == ((i,j) not in bare) for i,j in host)
    assert all(independent(G,G[i]&G[j]) for i,j in host)
    cap = 7+m-1
    guards = mask(set(X)|set(E))
    assert guards.bit_count()==cap-1 and G[p]==guards | 1<<v
    allmask = (1<<n)-1
    maximum = max(s.bit_count() for s in enumerate_independent(adjacency(n,bare),allmask)
                  if not (s>>v&1 and s&3 and s&12))
    assert maximum == cap
    old = allmask ^ (1<<v)
    for sign in [6,9]:
        k = bare | selected(sign,LINK)
        g = adjacency(n,k)
        assert all(independent(g,row) for row in g)
        tops = [s for s in enumerate_independent(g,old) if s.bit_count()==cap]
        assert tops and independent(g,guards)
        # Check all maximal p-free independent sets by recursive extension.
        ground = old ^ (1<<p)
        maximal = 0
        for s in enumerate_independent(g,ground):
            if any(ground>>i&1 and not s>>i&1 and not g[i]&s for i in range(n)):
                continue
            maximal += 1
            assert any(not t&s for t in tops)
        print('Lift m,order,cap,link,maxima,maximal p-free',m,n,cap,sign,len(tops),maximal)
        for change in ['add','delete']:
            if change=='add':
                e = k | {(4,13)}
                a,b = mask([p,0,1]),mask([2,3,7])
            else:
                e = k - {(1,7)}
                a,b = mask([p,2,3]), mask([0,1,6,7])
            h = adjacency(n,e)
            assert all(independent(h,row) for row in h)
            assert independent(h,a) and independent(h,b) and not a&b
            for s in enumerate_independent(h,old):
                assert s.bit_count() < cap or (s.bit_count()==cap and s&a and s&b)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for instance in [(2,0,0),(4,2,1),(8,2,1),(16,5,2),(16,8,2)]:
        coverage(*instance)
    for m in (2,4):
        lifted(m)
