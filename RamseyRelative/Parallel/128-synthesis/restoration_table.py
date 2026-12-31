"""Small regression tests for RestorationTable. No search over graph families."""
from itertools import product
from private_exchanges import subsets, pairs, edge, conflicts, safe


def matching(left, right, edges):
    mate = {}
    def visit(u, seen):
        for v in right:
            if v in seen or edge(u, v) not in edges:
                continue
            seen.add(v)
            if v not in mate or visit(mate[v], seen):
                mate[v] = u
                return True
        return False
    return sum(visit(u, set()) for u in left)


def witness(vertices, edges, core):
    bad = conflicts(vertices, edges)
    assert max(len(s) for s in subsets(vertices) if safe(s, bad)) == len(core)+1
    assert safe(core | {'x', 'y'}, conflicts(vertices, edges - {edge('x', 'y')}))
    return bad


def control(k):
    u, v, z = ([f'{letter}{i}' for i in range(k)] for letter in 'uvz')
    cross = {edge(u[i], v[j]) for i in range(1, k) for j in range(k) if i != j}
    left = {edge(a, c) for a, c in zip(u, z)}
    right = {edge(a, c) for a, c in zip(v, z)}
    edges = cross | left | right | {edge('x', 'y')}
    edges |= {edge('x', a) for a in u} | {edge('y', a) for a in v}
    assert witness(set(u+v+z+['x', 'y']), edges, set(z)) == edges
    assert matching(u, z, left) == matching(v, z, right) == k
    assert matching(u, v, cross) == k-1
    for a, b in product(subsets(u), subsets(v)):
        shortage = len(a)+len(b)-matching(a | b, z, left | right)
        assert shortage <= 1 + matching(a, b, cross)
    return 4**k


def triangles():
    core = set('abcd')
    edges = {edge('x','y')} | pairs('xuv') | pairs('uab') | pairs('vcd')
    bad = witness(core | set('xyuv'), edges, core)
    mixed = [f for f in bad if f <= core | set('uv')]
    assert len(mixed) == 2
    projections = [[edge(a, b) for a in f - core for b in f & core] for f in mixed]
    for projection in product(*projections):
        assert matching('uv', core, projection) == 2
    # Both starts require the whole same blocker, reducing the hitting cost to one.
    resources = [f | set('uv') for f in mixed]
    assert min(len(h) for h in subsets(core | set('uv'))
               if all(h & r for r in resources)) == 1


def flexible():
    # A choice of endpoint changes the attainable matching size.
    u, v, core = set('ab'), set('cd'), set('1234')
    base = {edge('a','1'), edge('b','2'), edge('c','1'), edge('d','2')}
    triples = [('a','c','3'), ('b','c','4'), ('a','d','3')]
    values = []
    for bits in product((0,1), repeat=len(triples)):
        graph = base | {edge(t[i],t[2]) for t,i in zip(triples,bits)}
        values.append(4-matching(u | v, core, graph))
    def forced(a):
        old = {z for z in core if any(edge(x,z) in base for x in a)}
        return old | {z for x,y,z in triples if x in a and y in a}
    assert max(values) == max(len(a)-len(forced(a)) for a in subsets(u | v))
    assert min(values) < max(values)


def table():
    # Saturate the traffic bound with repeated cells and two vetoes per cell.
    jobs = [(0, 0), (1, 0), (0, 1), (1, 1)] * 2
    width = 42
    pools = [[('pool', i, n) for n in range(width)] for i in range(2)]
    cols = [[('col', j, n) for n in range(width)] for j in range(2)]
    used = {p[0] for p in pools + cols}
    for i, j in jobs:
        offer = next({a, b} for a, b in zip(pools[i], cols[j])
                     if a not in used and b not in used)
        used.update(offer)
    assert len(used) == 4 + 2*len(jobs)


if __name__ == '__main__':
    flexible()
    triangles()
    table()
    print('Restricted matching tests:', sum(control(k) for k in range(1, 5)))
