"""Controls for Hitting.md. Complete trace families and a fixed cone signing."""
from itertools import combinations, product
from release import T, bit, red, blue, q, x, t, splits


def sets(mask):
    return [j for j in range(mask.bit_length()) if mask & bit(j)]


def test_prices():
    # A top trace avoiding p_x uses at least one leaf. On its z slots
    # all indices in the union of leaf labels are forced, the rest are free.
    cases = ties = 0
    for family in range(1,128):  # all nonempty families on three indices
        req = [A+1 for A in sets(family)]
        attainable = set()
        for used in range(1,bit(len(req))):
            union = 0
            for i in sets(used):
                union |= req[i]
            attainable.update(M for M in range(8) if M & union == union)
        for costs in product(range(1,4),repeat=3):
            feasible = []
            for S in range(8):
                works = all(M & S for M in attainable)
                assert works == all(A & S for A in req)
                if works:
                    feasible.append(sum(costs[i] for i in sets(S)))
            best = min(feasible)
            ties += feasible.count(best) > 1
            for budget in range(sum(costs)+1):
                assert any(k <= budget for k in feasible) == (best <= budget)
            cases += 1
    assert ties
    print('Weighted families on three indices, multiple optima:', cases,ties)


def systems(m):
    def cycles(k):
        return [bit(i+j) | bit(i+(j+1)%k)
                for i in range(0,6*m,k) for j in range(k)]
    return cycles(6),cycles(3)


def optimum(req):
    return min(S.bit_count() for S in range(bit(len(req))) if all(A & S for A in req))


def copy(req):
    """Build the selector before guards, using a cone for the core."""
    r = len(req)
    l = r*t
    w = 2*q
    z = w + r*q
    y = z + r*q
    n = y + 3*l - 2
    E = set()

    def add(i,j):
        assert i!=j
        E.add(tuple(sorted((i,j))))

    for u,v in red+blue:
        add(u,v)
    for u in range(x):
        add(x,u)
    for u in range(q):
        add(u,q+u)
        for j in range(r):
            add(w+r*u+j,z+r*u+j)
    for i,tri in enumerate(T):
        for a,A in enumerate(req):
            leaf = y+i*r+a
            for u in sets(tri):
                add(q+u,leaf)
                for j in sets(A):
                    add(w+r*u+j,leaf)
    for j,pair in enumerate(splits(0,l)):
        for s,leaves in enumerate(pair):
            for i in sets(leaves):
                add(y+i,y+l+2*j+s)
    adj = [set() for _ in range(n)]
    for u,v in E:
        adj[u].add(v)
        adj[v].add(u)
    assert {tuple(sorted((i,j,k))) for i,j in E for k in adj[i]&adj[j]} == {
        tuple(sets(tri)) for tri in T}
    # Compress interchangeable guards, keeping the rows at every core
    # vertex explicitly and the remaining counts by row type.
    special = {(u,z+r*u+j) for u in range(q) for j in range(r)}
    copies = 2*r+1
    ordinary = n*(n-1)//2-len(E)-len(special)
    M = (ordinary+n)*copies+len(special)
    guards = [copies*(n-len(row)) for row in adj]
    for i,j in special:
        guards[i] -= copies-1
        guards[j] -= copies-1
    assert sum(guards) == 2*M-n*copies
    deg = [len(adj[i])+guards[i] for i in range(n)]
    # Before the root and on both sides after its deletion.
    terminal = []
    for keep in (red,blue):
        H = {e for e in E if x not in e and (max(e)>=q or e in keep)}
        terminal.append([guards[i]+sum(i in e for e in H) for i in range(n) if i!=x])
    # The only variable incidences in X are w--leaf. All guards involving
    # core, marker or z have identical rows if these neighbourhoods coincide.
    return n,M,adj[:2*q]+adj[z:y],deg,terminal


def labelled():
    for m in (1,2,3):
        a,b = systems(m)
        assert optimum(a) == 3*m and optimum(b) == 4*m
        # One allowed triangle. A probe omits the indicated z endpoints.
        # It loses the bonus precisely when every leaf costs a w partner.
        first = None
        for S in range(bit(6*m)):
            if S.bit_count() > 3*m:
                continue
            bonus_a = any(not S & A for A in a)
            bonus_b = any(not S & A for A in b)
            if bonus_a != bonus_b:
                assert S.bit_count() == 3*m and bonus_b
                first = S
        assert first is not None
        left,right = copy(a),copy(b)
        assert left == right
        print('Equal degree data before and after deletion, m, X, M, prices:',
              m,*left[:2],3*m,4*m)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    test_prices()
    labelled()
