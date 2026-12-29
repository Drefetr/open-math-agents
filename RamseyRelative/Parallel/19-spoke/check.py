"""Finite controls for the paper proof. Python 3.10+, no solver or imports from the repo."""
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

INPUT = json.loads(Path(__file__).with_name("inputs.json").read_text())
A = INPUT["a"]
M = [str(x) for x in INPUT["link_vertices"]]
LINK = [(str(x), str(y), i) for x, y, i in INPUT["edges_xy_sign"]]


def pair(u, v):
    assert u != v
    return frozenset((u, v))


def rows(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def triangles(vertices, edges):
    adj = rows(vertices, edges)
    return {frozenset((x, y, z)) for x, y in edges for z in adj[x] & adj[y]}


def inside(edges, vertices):
    return {e for e in edges if e <= vertices}


def pairs(vertices):
    return {pair(u, v) for u, v in combinations(vertices, 2)}


def selector(block_legs, lam=None):
    # Each edge has a private centre. z0 is at the first input edge.
    signed = [set(), set()]
    base = {pair(A, x) for x in M}
    for j, (x, y, sign) in enumerate(LINK):
        z = f"z{j}"
        signed[sign].add(pair(x, y))
        for pos, u in enumerate((x, y)):
            signed[1-sign].add(pair(z, u))
            if pos in block_legs:
                for r in range(1 if lam is None else lam):
                    q = f"q{j}.{pos}" if lam is None else f"q{j}.{pos}.{r}"
                    signed[sign].update([pair(q, u), pair(q, z)])
        for r in range(lam or 0):
            copy = f"copy{j}.{r}"
            signed[1-sign].update([pair(copy, x), pair(copy, y)])
    assert not signed[0] & signed[1]
    base |= signed[0] | signed[1]
    core = set().union(*base)
    ts = triangles(core, base)
    adj = rows(core, base)
    assert not any(set.intersection(*(adj[v] for v in t)) for t in ts)  # K4
    assert {e for t in ts for e in pairs(t)} == base
    assert adj[A] == set(M) and inside(base, set(M)) == {pair(x, y) for x, y, _ in LINK}
    assert all(not triangles(core, side) for side in signed)

    listed = ts if lam is None else {
        frozenset((x, y, v)) for j, (x, y, _) in enumerate(LINK) for v in (A, f"z{j}")}
    assert listed <= ts
    ordered = sorted(listed, key=lambda t: sorted(t))
    leaves = {t: f"y{j}" for j, t in enumerate(ordered)}
    markers = {v: f"p.{v}" for v in core}
    bare = {pair(v, p) for v, p in markers.items()}
    for t, y in leaves.items():
        bare.update(pair(y, markers[v]) for v in t)
    nodes = []

    def tree(group):
        if len(group) == 1:
            return
        m = len(group) // 2
        u, v = (f"n{len(nodes)}.{i}" for i in range(2))
        nodes.append((u, v))
        bare.add(pair(u, v))
        bare.update(pair(u, leaf) for leaf in group[:m])
        bare.update(pair(v, leaf) for leaf in group[m:])
        tree(group[:m])
        tree(group[m:])

    tree(list(leaves.values()))
    host = bare | base
    vertices = set().union(*host)
    assert len(nodes) == len(listed) - 1
    assert triangles(vertices, host) == ts
    assert not bare & base
    cap = len(core) + len(nodes)
    attain = set(markers.values()) | {u for u, _ in nodes}
    assert len(attain) == cap and not inside(host, attain)
    witnesses = {}
    for t, leaf in leaves.items():
        w = {leaf} | set(t) | {markers[u] for u in core - t}
        w.update(u if pair(u, leaf) not in bare else v for u, v in nodes)
        assert len(w) == cap + 1 and inside(host, w) == pairs(t)
        witnesses[t] = w

    # A split terminal signing need not force noncolourability.
    # This is an explicit different signing of the whole core.
    red = inside(base, set(M)) | {e for e in base if any(v.startswith("q") for v in e)}
    assert not triangles(core, red) and not triangles(core, base-red)
    b = rows(vertices, bare)[A]
    assert b == {markers[A]}
    sides = [(s | bare) - {pair(A, v) for v in b} for s in signed]
    print(f"core={len(core)} triangles={len(ts)} leaves={len(listed)} host={len(vertices)} "
          f"edges={len(host)} cap={cap} B={sorted(b)}")
    return vertices, host, cap, sides, witnesses, b


def verify_output(vertices, edges, witnesses, expected_success):
    # The retained marker, leaf and pair edges bound independence by c+1.
    # Equality requires a leaf and all three points of its triangle.
    assert not triangles(vertices, edges)
    missed = [t for t in witnesses if not pairs(t) & edges]
    assert (not missed) == expected_success
    if missed:
        assert not inside(edges, witnesses[missed[0]])
    return missed


def run(control):
    print(control["name"])
    blocked = set(control["block_legs"]) == {0, 1}
    vertices, host, c, sides, witnesses, b = selector(control["block_legs"])
    for sign in (0, 1):
        h, other = sides[sign], sides[1-sign]
        n, opp = rows(vertices, h), rows(vertices, other)
        own, opposite = inside(h, set(M)), inside(other, set(M))
        by_edge, centres, negatives, positives = {}, {}, {}, {}
        for j, (x, y, i) in enumerate(LINK):
            if i != sign:
                continue
            e = pair(x, y)
            z = f"z{j}"
            assert opp[x] & opp[y] == {z}
            centres[e] = z
            by_edge[e] = j
            neg = witnesses[e | {z}]
            pos = witnesses[e | {A}] - {A}
            assert len(neg) == c + 1 and A not in neg and inside(h, neg) == {e}
            assert len(pos) == c and not inside(other, pos) and not pos & b
            assert pos & set(M) == e and inside(host, pos & set(M)) == {e}
            residual = neg - e
            assert len(residual) == c - 1 and z in residual
            assert not residual & (n[x] | n[y] | e)
            negatives[e], positives[e] = neg, pos
        good, covered, repair, joint = Counter(), Counter(), Counter(), Counter()
        solutions = {j: [] for j in by_edge.values()}
        star = 0
        for mask in range(1 << len(M)):
            u = {v for j, v in enumerate(M) if mask >> j & 1}
            erased = inside(own, u)
            untouched = {e for e in opposite if not u & e}
            assert erased or untouched  # unsatisfiability on the FULL link
            d = len(erased)
            old = h - erased
            before = old | {pair(A, v) for v in u | b}
            verify_output(vertices, before, witnesses, False)
            adj = rows(vertices, before)
            added = set()
            for e in erased:
                z = centres[e]
                legal = {pair(x, z) for x in e if not adj[x] & adj[z]}
                assert len(legal) == (0 if blocked else 1)
                added |= legal
                if blocked:
                    assert not inside(before, negatives[e])
            after = before | added
            ok = not untouched and not blocked
            verify_output(vertices, after, witnesses, ok)
            if ok:
                repair[d] += 1
            if untouched:
                for e in untouched:
                    assert not inside(after, witnesses[e | {A}])
                continue
            covered[d] += 1
            if d == 2:
                a1, a2 = list(erased)
                joint["overlap" if a1 & a2 else "matching"] += 1
            if d != 1:
                continue
            e, = erased
            j = by_edge[e]
            good[j] += 1
            solutions[j].append(mask)
            opp_row = b | (set(M) - u)
            assert positives[e].isdisjoint(opp_row)
            opposite_attempt = other | {pair(A, v) for v in opp_row}
            verify_output(vertices, opposite_attempt, witnesses, False)
            assert not inside(opposite_attempt, positives[e] | {A})
            if blocked:
                # Each of the two endpoint choices frees a leg by one
                # further marked erasure outside the link (README §2).
                z = centres[e]
                for x in e:
                    q, = n[x] & n[z]
                    assert not opp[x] & opp[q]
                    changed = (before - {pair(x, q)}) | {pair(x, z)}
                    verify_output(vertices, changed, witnesses, True)
                    star += 1
        assert set(good) == set(by_edge.values())
        assert joint["overlap"] and joint["matching"]
        print(f"  sign={sign} subsets={1 << len(M)} covered_by_erasure_count="
              f"{sorted(covered.items())} two_edges={sorted(joint.items())}")
        print(f"  repaired_with_legs={sorted(repair.items())} "
              f"successful_endpoint_moves={star}")
        for j in sorted(solutions):
            m = min(solutions[j])
            print(f"  e{j} clause_solutions={good[j]} "
                  f"first_U={','.join(v for i, v in enumerate(M) if m >> i & 1)}")
        if blocked and sign == 0:
            e = pair("0", "1")
            for kind, witness in [("negative", negatives[e]), ("positive", positives[e])]:
                print(f"  e0 {kind}=" + " ".join(sorted(witness)))
    return vertices, host


def selective_check(lam):
    '''Section 7 on the explicit colourable cores, including the copy paths.'''
    print(f"selective lambda={lam}")
    vertices, host, _, sides, witnesses, b = selector([0, 1], lam)
    for sign in (0, 1):
        h, other = sides[sign], sides[1-sign]
        n = rows(vertices, h)
        own = inside(h, set(M))
        opposite = inside(other, set(M))
        lifted = {}  # the two possible ways to add the designated leg
        for j, (x, y, i) in enumerate(LINK):
            e = pair(x, y)
            z = f"z{j}"
            if i != sign:
                paths = {z} | {f"copy{j}.{r}" for r in range(lam)}
                assert n[x] & n[y] == paths
                assert inside(h, witnesses[e | {A}]) == set()
                continue
            assert inside(h, witnesses[e | {z}]) == {e}
            for pos, u in enumerate((x, y)):
                q = {f"q{j}.{pos}.{r}" for r in range(lam)}
                assert n[u] & n[z] == q
                lifted[e, pos] = ({e} | {pair(u, v) for v in q}, pair(u, z))
        seen, costs, misses = 0, Counter(), 0
        for mask in range(1 << len(M)):
            u = {v for j, v in enumerate(M) if mask >> j & 1}
            if any(not e & u for e in opposite):
                misses += 1
                continue
            ls = sorted(inside(own, u), key=sorted)
            assert ls
            seen += 1
            for choice in range(1 << len(ls)):
                moves = [lifted[e, choice >> j & 1] for j, e in enumerate(ls)]
                erase = set().union(*(d for d, _ in moves))
                add = {leg for _, leg in moves}
                changed = (h - erase) | add
                cost = len(h ^ changed)
                assert cost == (lam + 2) * len(ls)
                assert changed <= host
                result = changed | {pair(A, v) for v in b | u}
                verify_output(vertices, result, witnesses, True)
                costs[cost] += 1
        assert min(costs) == lam + 2
        print(f"  sign={sign} covers={seen} noncovers={misses} "
              f"endpoint_choices_by_cost={sorted(costs.items())}")


def guard_check(vertices, host):
    # Check the guard rows locally, without any sampling or assumption of liveness.
    packets = list(map(set, INPUT["packets"]))
    y0 = (vertices - {A}) | {"p", "ell"}
    y = y0.union(*packets)
    assert sum(map(len, packets)) == len(y-y0)
    guard_rows = list(pairs(y0)-host)
    guard_rows.extend(p | {v} for p in packets for v in y0)
    guard_rows.extend(p | q for p, q in combinations_with_replacement(packets, 2))
    counts = Counter(e for g in guard_rows for e in pairs(g))
    assert set(counts) == pairs(y)-host
    special = pair("ell", "f")
    for k in INPUT["guard_costs"]:
        assert k * min(counts.values()) == k * counts[special] == k
        assert [g for g in guard_rows if special <= g] == [special]
        print(f"k={k} old_labels={len(y)} nonedges={len(counts)} "
              f"guards={k * len(guard_rows)} min_paths={k * min(counts.values())} "
              f"ell_f_paths={k * counts[special]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls = [run(control) for control in INPUT["controls"]]
    guard_check(*controls[0])
    for value in INPUT["clearing_costs"]:
        selective_check(value)
    print("All finite checks passed.")
