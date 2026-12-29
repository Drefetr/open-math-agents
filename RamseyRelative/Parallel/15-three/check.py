"""Finite controls for the two paper constructions. No random edges or solvers."""
from itertools import combinations, product


def check_sites():
    sites = "xyzuvwt"
    edges = "xy yz zv yt uv vw wt tu".split()
    independent = ["".join(g) for k in range(8) for g in combinations(sites, k)
                   if not any(a in g and b in g for a, b in edges)]
    assert max(map(len, independent)) == 4
    assert [g for g in independent if len(g) == 4] == ["xzuw"]
    count = 0
    for k, (x, z, u, v, w) in product((2, 3, 4), product((0, 1), repeat=5)):
        if (k == 2 and not x*z) or (k == 3 and not (x or z)):
            continue
        hits = {name for name, bit in zip("xzuvw", (x, z, u, v, w)) if bit}
        direct = all(hits.intersection(g) for g in independent if len(g) == k)
        reduced = {2: u and v and w, 3: (x or v) and (u or w),
                   4: x or z or u or w}[k]
        assert direct == bool(reduced)
        count += 1
    print(f"independent site masks={len(independent)} trace patterns={count}")


def check_reduction():
    """Enumerate abstract exteriors through four points, not ambient hosts."""
    total = first = full = 0
    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = [0] * n
            for k, (i, j) in enumerate(pairs):
                if mask >> k & 1:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
            if any(adj[i] & adj[j] for i, j in pairs if adj[i] >> j & 1):
                continue

            def nb(r):
                ans = 0
                for i in range(n):
                    if r >> i & 1:
                        ans |= adj[i]
                return ans

            def covers(r, family):
                return all(r & t for t in family)

            rows = [r for r in range(1 << n) if not r & nb(r)]
            for b in range(max(3, max(map(int.bit_count, rows))), n+1):
                tops, nears, low = [[r for r in rows if r.bit_count() == k]
                                    for k in (b, b-1, b-2)]
                trans = [r for r in rows if covers(r, tops)]
                for a, ap in product(trans, repeat=2):
                    if not covers(a | ap, nears):
                        continue
                    total += 1
                    demands = nears + [r for r in low if not r & (a | ap)]
                    direct = {v for v in trans if not v & ap and covers(a | v, nears)}
                    good = {v for v in direct if any(not (u | w) & v
                            and covers(u | w, demands) for u, w in product(trans, repeat=2))}
                    reduced = set()
                    for l in rows:
                        if l & (a | ap) or not covers(l | a, nears):
                            continue
                        assert all(t & l for t in tops if (t & a).bit_count() == 1)
                        q = a & ~(ap | nb(l))
                        if not covers(l | q, tops):
                            continue
                        for q0 in rows:
                            if q0 & ~q or not covers(l | q0, tops):
                                continue
                            if any(z != q0 and not z & ~q0 and covers(l | z, tops)
                                   for z in rows):
                                continue
                            reduced.add(l | q0)
                    first += bool(direct)
                    full += bool(good)
                    assert bool(direct) == bool(reduced) and reduced <= direct
                    for v in reduced:
                        options = [r for r in trans if not r & v]
                        maximal = [r for r in options
                                   if not any(z != r and not r & ~z for z in options)]
                        misses = [{d for d in demands if not r & d} for r in maximal]
                        assert (v in good) == any(not x & y for x, y in product(misses, repeat=2))
                    assert bool(good) == bool(good & reduced)
    print(f"abstract orders 3,4 anchor tuples={total} first={first} full={full}")


def skeleton(second, n=256, strings=4, group_size=128):
    """Index vertices in construction order, with links 0..3, root 4 and p 5."""
    graph = [{} for _ in range(6)]
    b = 4*n + 65

    def new(k=1):
        start = len(graph)
        graph.extend({} for _ in range(k))
        return list(range(start, start+k))

    def edge(x, y, sign=-1):
        assert x != y and y not in graph[x]
        graph[x][y] = graph[y][x] = sign

    def join(left, right):
        for x, y in product(left, right):
            edge(x, y)

    def attached(i, k):
        a = new(k)
        join([i], a)
        return a

    def signed(x, s):
        return {y for y, col in graph[x].items() if col in (-1, s)}

    def trace(ids, s, size):
        a = set(ids)
        assert len(a) == size
        assert all(not a.intersection(signed(x, s)) for x in a)
        return a

    edge(4, 5)
    for i in range(4):
        edge(4, i, i//2)
    for i, j in product(range(2), repeat=2):
        edge(i, j+2, 1 ^ i ^ j)
    cores = {(k, s): [] for k, s in product((0, 2), (0, 1))}
    for k, copy in product((0, 2), range(2)):
        other = 2-k
        h = {}
        for s, i, j in product(range(2), range(2), range(4)):
            x, = new()
            h[s, i, j] = x
            edge(x, k+i, s)
            if j < 2:
                edge(x, other+j, i ^ j)
            cores[k, s].append(x)
        for s, j in product(range(2), repeat=2):
            edge(h[s, 0, j], h[s, 1, j], 1-s)
        for i, j in product(range(2), range(4)):
            edge(h[0, i, j], h[1, 1-i, 1-j if j < 2 else j])
        for i, j, l in product(range(2), range(4), range(4)):
            if max(j, l) < 2:
                continue
            g, = attached(k+1-i, 1)
            edge(h[0, i, j], h[1, i, l], 0)
            edge(g, h[0, i, j], 1)
            edge(g, h[1, i, l], 0)
            for s in range(2):
                cores[k, s].append(g)
    T = [attached(i, 2*n) for i in range(4)]
    R0 = [attached(i, n//2) for i in range(4)]
    R1 = [attached(i, n//2) for i in range(4)]
    z = new(2)
    edge(*z)
    e, E, D, M = [], [], [], []
    for i in range(4):
        join([5], R0[i][:2])
        x, y = new(2)
        e.append((x, y))
        edge(x, y)
        other = 2 if i < 2 else 0
        edge(x, other)
        edge(y, other+1)
        E.append([[v for v, c in graph[i].items() if v >= 6 and c == s]
                  for s in range(2)])
        assert list(map(len, E[i])) == [12, 12]
        D.append([new(12), new(12)])
        for s in range(2):
            join(E[i][s], D[i][s])
        join(D[i][0], D[i][1])
        slots = [new(2) for _ in range(n+13-int(second and i != 1))]
        for pair in slots:
            edge(*pair)
        M.append(slots)
    leaf_tests = string_tests = 0
    if second:
        q, = new()
        S = new(strings)
        O = new(b-11-strings)
        edge(2, O[0])
        edge(3, O[1])
        R = [q] + S + O
        phi = R0[0][:2]
        K = phi + sum((row[:2] for row in T), [])
        B = new(8)
        join(K, B)
        code = []
        assert strings >= 2 and strings & (strings-1) == 0
        for col in range(strings.bit_length()-1):
            for j in range(strings):
                x = R0[0][2+len(code)]
                y, = new()
                code.append((x, y))
                edge(q, y)
                for k, v in enumerate(S):
                    edge(v, (x, y)[k >> col & 1])
                edge(x, y)
        Y = new(n//2 + len(M[0]))
        join([q], Y)
        assert all(sum(bool(set(pair) <= (graph[a].keys() | graph[d].keys()))
                       for pair in code) >= strings for a, d in combinations(S, 2))
        targets = []
        for j, start in enumerate(range(0, len(O), group_size)):
            leaves = O[start:start+group_size]
            pairs = []

            def tree(g):
                if len(g) == 1:
                    return
                mid = len(g)//2
                x, y = new(2)
                pairs.append([x, y])
                edge(x, y)
                join([x], g[:mid])
                join([y], g[mid:])
                tree(g[:mid])
                tree(g[mid:])

            tree(leaves)
            d = T[2][2+j]
            fillers = new(b-4-len(leaves))
            assert len(fillers) >= 20*strings
            for idx, w in enumerate(fillers+sum(pairs, [])+[d]):
                edge(S[idx % strings], w)
            join([q], fillers[:20])
            targets.append((leaves, pairs, d, fillers))
        for pool in [T[1], T[2], R0[1], R0[2], R0[3], R1[0]]:
            sources = S if pool is R1[0] else [q]+S
            assert len(pool) >= 20*len(sources)+2+len(targets)
            for k, x in enumerate(sources, 1):
                join([x], pool[len(pool)-20*k:len(pool)-20*(k-1)])
    triangles = 0
    for a, row in enumerate(graph):
        for d, sign in row.items():
            if d < a:
                continue
            common = row.keys() & graph[d].keys()
            assert bool(common) == (sign >= 0)
            for v in common:
                assert not common.intersection(graph[v])
                assert {sign, row[v], graph[d][v]} == {0, 1}
                triangles += v > d
    tops, near_checks = 0, 0
    for s in range(2):
        rows = [signed(i, s) - set(range(6)) for i in range(4)]
        if second:
            V = trace(R+T[1][:2]+T[2][:2]+T[3][:2], s, len(R)+6)
            assert not V & rows[0]
            top = trace(R+K, s, b)
            low = trace(R+B, s, b-2)
            assert not low & (rows[0] | rows[1])
            assert all(y in graph[x] for x, y in product(top-V, low-V))
            for leaves, pairs, d, fillers in targets:
                for leaf in leaves:
                    witness = phi+[d, leaf]+fillers
                    witness += [next(x for x in pair if leaf not in graph[x]) for pair in pairs]
                    near = trace(witness, s, b-1)
                    assert not near & rows[1] and near & V == {leaf}
                    assert all(x in rows[0] or any(y in graph[x] for y in S)
                               for x in near-{leaf})
                    leaf_tests += 1
        for k, v in product((0, 2), z):
            top = trace(T[k]+T[k+1]+cores[k, s]+[v], s, b)
            assert top - rows[k] - rows[k+1] == {v}
            assert all(len(top & r) >= 2 for r in rows)
            assert not second or top & V
            tops += 1
        for i in range(4):
            bare = {w for w, col in graph[i].items() if w >= 6 and col == -1}
            for opt, endpoint, side in product(range(2), e[i], range(2)):
                base = bare | set(E[i][opt]+D[i][1-opt]+[endpoint])
                witness = base | {pair[side] for pair in M[i]}
                if second and i == 0:
                    witness.add(q)
                near = trace(witness, s, b-1)
                assert not near & rows[i ^ 1]
                assert not second or near & V
                near_checks += 1
                if second and i == 0 and side == 0:
                    fixed = (base - set(R1[0]) - {x for x, y in code}) | set(Y)
                    for v in S:
                        slots = {x if y in graph[v] else y for x, y in code}
                        alt = trace(fixed | slots | {v}, s, b-1)
                        assert not alt & rows[1] and alt & V == {v}
                        string_tests += 1
    print(f"family={1+int(second)} n={n} vertices={len(graph)} "
          f"edges={sum(map(len, graph))//2} triangles={triangles}")
    print(f"shore tops={tops} original nears={near_checks} "
          f"string nears={string_tests} leaf nears={leaf_tests}")
    if second:
        print(f"strings={strings} group limit={group_size} targets={len(targets)} "
              f"forced={len(R)} first witness={len(V)} top={b} lower={b-2}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_sites()
    check_reduction()
    skeleton(False)
    skeleton(True)
