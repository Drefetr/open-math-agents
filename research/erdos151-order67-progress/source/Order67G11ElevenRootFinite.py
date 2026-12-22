"""Verify the degree-eleven six-vertex certificate with integer arithmetic.
Each dual charges repeated edges at half rate as in ElevenRootFinite. An
empty price tree requests the exact residual support search instead.
Independent of Lean, this checks multisets enumerated by a least-fanout
unmet support requirement, with no dependence on the Lean row order.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent


def subsets(xs):
    for size in range(len(xs)+1):
        yield from combinations(xs, size)


def pairs(xs):
    return set(combinations(sorted(xs), 2))


def pack(edges):
    return sum(1 << (9*a+b) for i,j in edges for a,b in ((i,j),(j,i)))


def row(n, c, cert, stats):
    V = range(n)
    G = {e for e in pairs(V) if c >> (9*e[0]+e[1]) & 1}
    assert c == pack(G)
    order = sorted(G)
    triangles = [pairs(T) for T in combinations(V, 3) if pairs(T) <= G]
    marked = set().union(*triangles)
    demands = []
    for T in combinations(V, 3):
        L = pairs(T) & G
        if len(L) == 3 or not L <= marked:
            continue
        assert L
        i,j,k = next((i,j,k) for i,j,k in permutations(T)
                     if pairs((i,j)) <= L and not pairs((j,k)) & L)
        demands.append((len(L), (i,j,k), L))
    demands.sort()
    rows = []
    for J in subsets(V):
        E = pairs(J) & G
        if not E or any(T <= E for T in triangles):
            continue
        for repeat in subsets(sorted(E)):
            R = set(repeat)
            alpha = max(len(U) for U in subsets(J) if not pairs(U) & R)
            if alpha <= 3:
                rows.append((E, R, alpha, len(J)))
    stats['rows'] += len(rows)
    claims = {}
    for key, trees in cert.items():
        bits = int(key)
        X = {e for e in G if bits >> (9*e[0]+e[1]) & 1}
        assert bits == pack(X) and all(X & L for _,_,L in demands)
        def twice(i):
            return bool(pairs({j for j in V if j != i and pairs((i,j)) <= X}) & G)
        count = sum(map(twice, V))
        assert count >= (4 if n == 6 else n)

        def tree(p, goal, kind, on=frozenset(), off=frozenset()):
            if len(p) == 3:
                j, yes, no = p
                assert type(j) is int and 0 <= j < len(order)
                edge = order[j]
                assert edge not in on | off
                u,v = edge
                a = tree(yes, goal, kind, on | {edge}, off)
                b = tree(no, goal, kind, on, off | {edge})
                stats['splits'] += 1
                return f"(.branch ({u},{v}) {a} {b})"
            assert len(p) == len(order) and all(type(a) is int and 0 <= a < 16384 for a in p)
            w = dict(zip(order, p))
            assert sum(w[e] for e in X | on) > 4096*(goal-1)
            for E,R,alpha,inc in rows:
                if (E-R)&on or R&off:
                    continue
                assert 2*sum(w[e] for e in E)-sum(w[e] for e in R) <= 8192*(inc if kind else alpha)
                stats['inequalities'] += 1
            stats['leaves'] += 1
            weights = sum(w[i,j] << (14*(9*i+j)) for i,j in order)
            return f"(.leaf {weights})"

        if not trees:
            W = [4] if c == 846903533902350 else [0,1,2]
            exact(n, G, X, set(W), stats)
            how = f"(.exactRows {W})"
        else:
            assert len(trees) == 1
            how = "(.dual " + tree(trees[0],9,False) + ")"
        claims[frozenset(X)] = f"⟨{bits}, {how}⟩"
    used = set()
    def plan(F):
        for X in claims:
            if X <= F:
                used.add(X)
                return f"(.save {pack(X)})"
        k, (a,b,d), _ = next(request for request in demands if not F & request[2])
        left = plan(F | pairs((a,b)))
        if k == 1:
            return f"(.one {a} {b} {d} {left})"
        right = plan(F | pairs((a,d)))
        return f"(.either {a} {b} {d} {left} {right})"
    path = plan(set())
    assert used == set(claims)
    stats['claims'] += len(used)
    return f"⟨{c}, [" + ",\n    ".join(claims.values()) + f"],\n    {path}⟩"


def exact(n, G, X, W, stats):
    V = range(n)
    pool = []
    for J in subsets(V):
        if any(pairs(T) <= G for T in combinations(J,3)):
            continue
        for m in range(1,4):
            asks = [pairs(U)&G for U in combinations(J,m+1)]
            if all(asks):
                pool.append((set(J),m,pairs(J)&G,asks))
    def go(taken,allow,budget,once,repeat,pending):
        stats['visits'] += 1
        if not budget:
            if pending:
                return
            stats['finishes'] += 1
            A = [{k for k,(J,_) in enumerate(taken) if i in J} for i in V]
            if not all(A):
                return
            score = 2*len(G)
            for J,m in taken:
                cost = sum(any(not pairs(U)&repeat and not pairs((*U,z))&G-pairs(U)
                               for U in combinations(J,m))
                           for z in V if z not in J)
                score += len(J) + max(cost,3 if m==1 else 0)
            full = 11 - len(taken)
            if score+6*full <= 78:
                assert score+7*full > 78
                assert len(W) in (1,3)
                assert all(A[i]<=A[j] or A[j]<=A[i] for i,j in G if (i in W)!=(j in W))
            return
        candidates = [j for j in allow if pool[j][1]<=budget]
        if pending:
            candidates = min(([j for j in candidates if pool[j][2]&R] for R in pending), key=len)
        for j in candidates:
            J,m,E,new = pool[j]
            left = [P for P in pending if not P&E]+[P for P in new if not P&once]
            if m<budget or not left:
                go(taken+[(J,m)],allow,budget-m,once|E,repeat|(once&E),left)
            allow = allow-{j}
    go([],set(range(len(pool))),8,set(),set(),[{e} for e in X])


def render(n, codes, data):
    stats = Counter()
    out = [f"""import Order67G11ElevenRootFiniteCheck
import Order67G11ZeroAtlasData

/-! Generated by Order67G11ElevenRootFinite.py. Exact certificates at order {n}. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.Size{n}
set_option maxHeartbeats 0
set_option maxRecDepth 65536
"""]
    for i,c in enumerate(codes):
        cert = row(n, c, data.pop(str(c)), stats)
        out.append(f"""
def entry{i} : Entry := {cert}

theorem passed{i} : entry{i}.valid = true := by decide +kernel
""")
    items = ",".join(f"entry{i}" for i in range(len(codes)))
    tests = ",".join(f"passed{i}" for i in range(len(codes)))
    out.append(f"""
def entries : List (Entry) := [{items}]

theorem covered : entries.map Entry.code = ZeroAtlas.catalog {n} := rfl

theorem verified : entries.all Entry.valid = true := by
  simp only [entries,List.all_cons,{tests},List.all_nil,Bool.and_true]

#print axioms covered
#print axioms verified
end Erdos151.Order67.G11.PureAnchor.Eleven.Size{n}
""")
    print(n, 'graphs', len(codes), *[f'{k} {stats[k]}' for k in sorted(stats)])
    return "".join(out)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Regenerate the checked Lean module')
    write = parser.parse_args().write
    raw = Path(__file__).with_suffix('.json').read_bytes()
    print("Order67G11ElevenRootFinite.json", hashlib.sha256(raw).hexdigest())
    data = json.loads(raw)
    atlas = (ROOT / 'Order67G11ZeroAtlasData.lean').read_text(encoding='utf-8-sig')
    for n in (6,):
        codes = json.loads(re.search(rf'\| {n} => (\[[^\]]+\])', atlas)[1])
        text = render(n, codes, data)
        path = ROOT / f'Order67G11ElevenRootFinite{n}.lean'
        if write:
            path.write_text(text, encoding='utf8', newline='\n')
        assert text == path.read_text(encoding='utf-8-sig')
    assert not data
