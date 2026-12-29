"""Finite local checks for Hybrid.md. No implicit cap or separation claim."""

from itertools import combinations, product


def subsets(points, bound=None):
    points = sorted(points)
    for j in range(1 + (len(points) if bound is None else bound)):
        for choice in combinations(points, j):
            yield set(choice)


def independent(points, graph):
    return all(not (graph[x] & points) for x in points)


def sites():
    graph = {x: set() for x in 'xyzuvwt'}
    for i, j in 'xy yz xv zv yt uv vw wt tu'.split():
        graph[i].add(j)
        graph[j].add(i)
    free = [I for I in subsets(graph) if independent(I, graph)]
    assert [sum(len(I) == j for I in free) for j in range(5)] == [1, 7, 12, 6, 1]
    assert [I for I in free if len(I) >= 4] == [set('xzuw')]
    assert all(I & set('uwt') for I in free if len(I) == 3)
    assert {''.join(sorted(I)) for I in free if len(I) == 2 and not I & set('uwt')} == {'xz', 'vy'}
    assert all(I & set('uw') or I == set('xzt') for I in free if len(I) == 3)
    assert all(I & set('uw') or I & set('xzvy') for I in free if len(I) == 2)
    # Verify the cap by taking every exterior subset of a planted trace.
    # For each occupied set of sites only the largest such subset is needed.
    def audit(rows, tops, lowers):
        for I in free:
            if len(I) < 2:
                continue
            forbidden = set().union(*(rows[i] for i in I))
            for trace in tops:
                if len(I) < 4 or lowers is not None:
                    assert len(trace - forbidden) + len(I) <= len(trace) + 1
            if lowers is not None:
                for trace in lowers:
                    assert len(trace - forbidden) + len(I) <= len(trace) + 3
    return graph, audit


def control(k, deficits):
    n, s = 36, 5
    b = n + s
    m = b - 2
    adj = {}

    def new(count):
        labels = list(range(len(adj), len(adj) + count))
        adj.update({x: set() for x in labels})
        return labels

    def join(X, Y):
        for x, y in product(X, Y):
            assert x != y and x not in adj[y]
            adj[x].add(y)
            adj[y].add(x)

    def path(size):
        points = new(size)
        for x, y in zip(points, points[1:]):
            join([x], [y])
        return points

    bits = (0, 1)
    Q = path(2*s)
    parts = [set(Q[j::2]) for j in bits]
    arcs = [[path(4) for _ in range(k+1)] for _ in bits]
    anchor = [[set() for _ in bits] for _ in bits]
    for i in bits:
        for arc in arcs[i]:
            for j in bits:
                anchor[i][j].update(arc[j::2])

    D, blockers, ordinary, X = [], [], [], []
    pairs, charges, flips, edits = 0, 0, 0, 0
    for sig, d in enumerate(deficits):
        l = d + 2
        assert k + 1 <= d and n - 2*l >= 16
        D.append([new(l) for _ in bits])
        blockers.append([new(d) for _ in bits])
        ordinary.append(new(n-2*l))
        X.append(set(sum(D[sig], []) + ordinary[sig]))
        for i in bits:
            for j in bits:
                anchor[i][j].update(D[sig][i][j::2])
            join(blockers[sig][i], D[sig][i])
            for arc in arcs[i]:
                join(blockers[sig][i], [arc[0], arc[-1]])
        # Test both shore orders of the cyclic designated target classes.
        targets = [{D[sig][0][j], D[sig][1][(j+a) % l]}
                   for j in range(l) for a in range(k+1)]
        for i in bits:
            for released in subsets(D[sig][i], k):
                forced = {z for z in D[sig][1-i] if any(
                    z in t and not t & released for t in targets)}
                assert forced == set(D[sig][1-i])
                pairs += 1
        # Verify all blocker and link choices under this bulk dominance.
        for selected in subsets(sum(blockers[sig], [])):
            forbidden = set().union(*(adj[z] for z in selected)) & X[sig]
            hit = {i for i in bits if selected & set(blockers[sig][i])}
            for links in subsets(range(4)):
                lost = set(forbidden)
                for v in links:
                    lost.update(anchor[v // 2][v % 2] & X[sig])
                a = sum(v // 2 not in hit for v in links)
                assert len(lost) - len(selected) >= 2*len(hit) + a >= len(links)
                assert not lost & set(ordinary[sig])
                charges += 1

    # A small connected replacement for the sampled cross graph.
    for sig in bits:
        for j, z in enumerate(sum(D[sig], [])):
            join([z], [ordinary[1-sig][j]])
    join([ordinary[0][1]], [ordinary[1][1]])
    for sig in bits:
        join(ordinary[sig][2:], [ordinary[1-sig][1]])
        join([ordinary[sig][0]], [ordinary[1-sig][1]])
    join([Q[0]], [ordinary[1][0]])
    assert all(independent(adj[z], adj) for z in adj)
    assert all(independent(row, adj) for pair in anchor for row in pair)
    tops = [X[j] | parts[j] for j in bits]
    assert all(len(I) == b and independent(I, adj) for I in tops)
    site_graph, audit = sites()

    for i in bits:
        A, Ap = anchor[i]
        B = A | Ap
        forced = [I - B for I in tops]
        support = forced[0] | forced[1]
        assert all(len(forced[j]) == m-deficits[j] for j in bits)
        seen = {Q[0]}
        stack = list(seen)
        while stack:
            fresh = (adj[stack.pop()] & support) - seen
            seen.update(fresh)
            stack.extend(fresh)
        assert seen == support

        # X, X' or both. No internal path may admit duplication.
        for arc in arcs[i]:
            valid = []
            for bits4 in product((1, 2, 3), repeat=4):
                rows = [{z for z, mask in zip(arc, bits4) if mask & c}
                        for c in (1, 2)]
                if all(independent(row, adj) for row in rows):
                    valid.append(bits4)
                    assert all(row & adj[q] for row in rows
                               for group in blockers for q in group[i])
            assert len(valid) == 2
        for gone in subsets(sum(arcs[i], []), k):
            assert any(not gone.intersection(arc) for arc in arcs[i])
            edits += 1

        lowers = []
        for sig in bits:
            V, Y = forced[sig], forced[1-sig]
            assert independent(Y, adj) and independent(V, adj)
            I = tops[sig]
            assert not I & Y
            assert all(adj[z] & Y for z in I - V)
            M = V | set(blockers[sig][i])
            lowers.append(M)
            assert not B & M and len(M) == m and independent(M, adj)
            # Only projections to (I union M) outside V matter.
            legal = [row for row in subsets((I | M) - V) if independent(row, adj)]
            for U, W in product(legal, repeat=2):
                assert not (U & I and W & I and (U | W) & M)
                flips += 1

        V, Y = forced
        K = set(D[0][i][:2] + ordinary[1][-2:])
        T = set(D[1][i][:2] + ordinary[0][-2:])
        rows = dict(x=A, y=Y, z=Ap, u=K, v=V, w=K, t=T)
        for z in rows:
            assert independent(rows[z], adj)
            assert all(not rows[z] & rows[j] for j in site_graph[z])
        for lost in subsets([z for side in D for z in side[i]], k):
            audit(dict(rows, x=A-lost, z=Ap-lost), tops, None)
            edits += 1
        # Three further independent ordinary points per bulk pay all ranks.
        R = {ordinary[0][3], ordinary[1][3]}
        S = set(ordinary[0][4:7] + ordinary[1][4:7])
        rows = dict(x=A, y=R, z=Ap, u=S, v=R, w=S, t=set())
        for z in rows:
            assert independent(rows[z], adj)
            assert all(not rows[z] & rows[j] for j in site_graph[z])
        audit(rows, tops, lowers)
    print(k, *deficits, pairs, charges, edits, flips)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('k d+ d- partner-tests budget-tests local-edits projected-row-pairs')
    for k, ds in ((1, (2, 3)), (2, (4, 3)), (3, (4, 5)), (4, (6, 5))):
        control(k, ds)
