"""Literal, independent controls for the small inputs and CLI failure modes."""
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise SystemExit('enable assertions')
tmp = Path(sys.argv[1])


def read(name):
    return json.loads((tmp / name).read_text())


def masks(sets):
    return sorted(sum(1 << i for i in s) for s in sets)


def digest(numbers):
    return sha256(''.join(str(x)+'\n' for x in numbers).encode()).hexdigest()


def subsets(V, h):
    for k in range(h+1):
        yield from map(frozenset, combinations(V, k))


def direct(name):
    data, out = read(name+'.input'), read(name+'.out')
    n, r, z, h = map(data.get, ('n', 'r', 'zero', 'h'))
    V = frozenset(range(n))
    E = set(map(frozenset, data['edges']))
    N = {i: frozenset(j for j in V if {i, j} in E) for i in V}
    S = N[z]

    def induced(X):
        return frozenset(e for e in E if e <= X)

    if n <= 13:
        free = [t for t in subsets(V, n) if not induced(t)]
        assert max(map(len, free)) == r
        tops = [t for t in free if len(t) == r]
        candidates = subsets(V, n)
    else:
        # See README for the two short proofs justifying these exact ranges.
        assert n == 3*r-1 and z == 0
        assert all(({i, j} in E) == (r <= (i-j) % n < 2*r) for i in V for j in V)
        tops = [frozenset((j+i) % n for j in range(r)) for i in V]
        candidates = (x | I for x in subsets(V-S, 2*h) for I in subsets(S, r))
    A = [t for t in tops if z not in t]
    B = [t for t in tops if z in t]
    P = [t for t in A if len(t & S) == 1]
    assert list(map(len, (A, B, P))) == out['supports']
    assert digest(masks(tops)) == out['supports_sha256']
    rows = {}
    cheap = 0
    for X in candidates:
        if n > 13 and sum(len(N[i] & X) for i in X) > 2*h:
            continue
        F = induced(X)
        if len(F) <= h:
            cheap += 1
            if all(t & X for t in A):
                rows[X] = F
    assert len(rows) == out['eligible'] and digest(masks(rows)) == out['eligible_sha256']
    assert out['by_cost'] == [sum(len(F) == j for F in rows.values()) for j in range(h+1)]
    if name == '13':
        assert cheap == 1951
        if (tmp/'Projection.json').exists():
            old = read('Projection.json')
            assert sorted(old['accepted']) == masks(rows)
            assert sorted(old['tops']) == masks(tops)
    fail = out['failures']
    assert any(len(X-S) > len(F) for X, F in rows.items()) == bool(fail['i'])
    if fail['i']:
        f = fail['i']
        X = frozenset(f['X'])
        assert len(X-S) > len(rows[X]) == f['e'] and X-S == set(f['x'])
    pairs = 0
    bad = False
    misses = {X: {i for i, t in enumerate(B) if not t & X} for X in rows}
    for (X, F), (Y, G) in combinations_with_replacement(rows.items(), 2):
        if len(F | G) <= h:
            pairs += 1
            if not (misses[X] & misses[Y]):
                bad = True
    assert pairs == out['pairs'] and bad == bool(fail['ii'])
    if bad:
        f = fail['ii']
        X, Y = frozenset(f['X']), frozenset(f['Y'])
        assert len(rows[X] | rows[Y]) == f['union'] <= h and not misses[X] & misses[Y]
    exceptions = []
    minimum = n
    found = False
    count = 0
    for D in subsets(V, h):
        count += 1
        L = {i for i in S if all(t & D for t in P if i in t)}
        if len(L) > len(D):
            exceptions.append(sorted(D))
        for X, F in rows.items():
            x = X - S
            if x <= D:
                c = len(F) + len(D) - len(x) + sum(len(N[j] & (S-D)) for j in D-S-x)
                minimum = min(minimum, c-len(L))
                if out['minimum'] == dict(X=sorted(X), D=sorted(D), L=sorted(L), c=c):
                    found = True
    assert found and count == out['damage_sets'] and len(exceptions) == out['excessive_loss']
    f = out['minimum']
    assert minimum == out['min_c_minus_loss'] == f['c'] - len(f['L'])
    assert minimum+r-h == out['relaxed_margin']
    assert fail['iii'] == (f if minimum < 0 else None)
    assert fail['relaxed'] == (f if minimum+r-h <= 0 else None)
    if name == '13':
        assert sorted(exceptions) == [[2, 6, 7], [3, 4, 9], [4, 9, 10], [6, 7, 11]]
        print('13 literal exceptions', sorted(exceptions))
    print('direct', name, len(rows), pairs, minimum, minimum+r-h)
    return masks(rows)


def invoke(graph, code, status, *args):
    (tmp/'test').write_text(json.dumps(graph))
    proc = run([sys.executable, '-B', 'verify.py', str(tmp/'test'), *args],
               capture_output=True, text=True, timeout=30)
    assert proc.returncode == code, proc
    result = json.loads(proc.stdout)
    assert result['status'] == status, result
    return result


m13 = direct('13')
for name in ('bipartite', 'andrasfai0', 'andrasfai1', 'andrasfai2'):
    direct(name)

# Transform the entire external list, independently of the verifier.
old = list(map(int, Path('../48-synthesis/Eligible.txt').read_text().split()))
assert len(set(old)) == len(old) == 4568
edges = [(1 << i) | (1 << j) for i, j in read('35.input')['edges']]
for name in ('35', 'cheap', 'permuted'):
    out = read(name+'.out')
    rows = [x for x in old if sum(x & e == e for e in edges) <= out['h']]
    if name == 'permuted':
        rows = [sum(1 << ((12*i+3) % 35) for i in range(35) if x >> i & 1) for x in rows]
    assert out['eligible_sha256'] == digest(sorted(rows))
    assert out['supports'] == [2592, 768, 750] and out['first'] is None
    assert (out['eligible'], out['pairs'], out['excessive_loss']) == (
        (335, 3602, 0) if name == 'cheap' else (4568, 176525, 9396))
    print('external list', name, len(rows), out['pairs'], out['relaxed_margin'])

data = read('13.input')
bad = tmp/'bad'
for rows in (m13[1:], m13 + [m13[0]], [0] + m13[1:]):
    bad.write_text(' '.join(map(str, rows)))
    invoke(data, 1, 'REJECTED', '--eligible', str(bad))
for key in ('pairs', 'relaxed_margin'):
    report = read('13.out')
    report[key] += 1
    bad.write_text(json.dumps(report))
    invoke(data, 1, 'REJECTED', '--check', str(bad))
invoke(dict(data, edges=data['edges']+[data['edges'][0][::-1]]), 1, 'REJECTED')
assert 'degree' in invoke(dict(data, edges=data['edges'][1:]), 0, 'STRUCTURE')
for n, r, edge, key in [
    (3, 2, lambda i, j: True, 'triangle'),
    (6, 2, lambda i, j: (j-i) in (1, 5), 'far'),
    (10, 3, lambda i, j: not two[i] & two[j], 'independent')
]:
    two = list(map(set, combinations(range(5), 2)))
    g = dict(n=n, r=r, zero=0, h=1, edges=[[i, j] for i, j in combinations(range(n), 2) if edge(i, j)])
    assert key in invoke(g, 0, 'STRUCTURE')
print('three corrupt lists, two corrupt reports, duplicate edge, four structural failures checked')
print('zero limit', invoke(data, 2, 'UNKNOWN', '--seconds', '0'))
