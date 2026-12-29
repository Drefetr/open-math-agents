"""Independent finite projection verifier. Python >=3.10, standard library."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import comb
import signal
import sys


def ones(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length() - 1
        mask ^= t


def disjoint(family, n):
    """Bit k of column i is set exactly when support k avoids i."""
    cols = [(1 << len(family)) - 1] * n
    for k, a in enumerate(family):
        for i in ones(a):
            cols[i] ^= 1 << k
    return cols


class TooLarge(Exception):
    pass


def supports(adj, r):
    """Maximal cliques in the complement by pivoting. Detect alpha > r."""
    full = (1 << len(adj)) - 1
    co = [full ^ (a | 1 << i) for i, a in enumerate(adj)]
    tops = []

    def visit(fixed, pool, done, need):
        if not need:
            if pool | done:
                extra = next(ones(pool | done))
                raise TooLarge(list(ones(fixed | 1 << extra)))
            tops.append(fixed)
            return
        if pool.bit_count() < need:
            return
        pivot = next(ones(pool | done))
        for i in ones(pool & ~co[pivot]):
            pool ^= 1 << i
            visit(fixed | 1 << i, pool & co[i], done & co[i], need - 1)
            done |= 1 << i

    visit(0, full, 0, r)
    return sorted(tops)


def eligible(adj, S, A, h):
    """Split off the outside part. Track singletons forced on the inside."""
    n = len(adj)
    full = (1 << n) - 1
    inside = list(ones(S))
    avoid = disjoint(A, n)
    singles = {i: 0 for i in inside}
    for k, t in enumerate(A):
        if (t & S).bit_count() == 1:
            singles[next(ones(t & S))] |= 1 << k

    def fill(row, pool, price, left):
        if not left:
            yield row
        for i in ones(pool):
            pool ^= 1 << i
            new = price + (adj[i] & row).bit_count()
            if new <= h:
                yield from fill(row | 1 << i, pool, new, left & avoid[i])

    def outside(x, pool, price, left):
        # Forced choices at this x need not stay forced for larger x.
        # Never prune the recursive call below using the inside cost.
        row = x
        cost = price
        rest = left
        for i in inside:
            if left & singles[i]:
                cost += (x & adj[i]).bit_count()
                if cost > h:
                    break
                row |= 1 << i
                rest &= avoid[i]
        else:
            yield from fill(row, S & ~row, cost, rest)
        for j in ones(pool):
            pool ^= 1 << j
            new = price + (x & adj[j]).bit_count()
            if new <= h:
                yield from outside(x | 1 << j, pool, new, left & avoid[j])

    return sorted(outside(0, full ^ S, 0, (1 << len(A)) - 1))


def loss(adj, S, P, h, cheapest):
    """Exact minimum c-|L|, with optimum inside damage by sorting."""
    n = len(adj)
    avoid = disjoint(P, n)
    groups = [(i, ((1 << len(P)) - 1) ^ avoid[i]) for i in ones(S)]
    low = min(c - x.bit_count() for x, (c, _) in cheapest.items())
    best = 1  # X=S, D=empty gives <= 0, so we will get a witness
    arg = None
    exceptional = total = 0
    # Number of inside subsets with fewer than ell-k points in L(U).
    counts = {}
    for k in range(h + 1):
        for ell in range(len(groups)+1):
            counts[k, ell] = sum(
                comb(ell, a) * comb(len(groups)-ell, b)
                for a in range(min(ell-k, h-k+1))
                for b in range(h-k-a+1))
    sizes = [sum(comb(len(groups), j) for j in range(h-k+1)) for k in range(h+1)]

    def visit(U, pool, k, alive):
        nonlocal best, arg, exceptional, total
        total += sizes[k]
        L = 0
        for i, group in groups:
            if not alive & group:
                L |= 1 << i
        ell = L.bit_count()
        exceptional += counts[k, ell]
        # Inside supplements cost at least their own increase in loss
        # before the nonnegative neighbour term.
        if k - ell + low < best:
            x = U
            while True:
                if x in cheapest:
                    e, X = cheapest[x]
                    base = e + k - x.bit_count() - ell
                    if base < best:
                        savings = []
                        charge = 0
                        for i, _ in groups:
                            a = (adj[i] & (U ^ x)).bit_count()
                            charge += a
                            saving = a - ((L >> i) & 1)
                            if saving > 0:
                                savings.append((saving, i))
                        I = 0
                        for saving, i in sorted(savings, reverse=True)[:h-k]:
                            charge -= saving
                            I |= 1 << i
                        if base + charge < best:
                            best = base + charge
                            arg = X, U | I, L | I
                if not x:
                    break
                x = (x - 1) & U
        if k < h:
            for j in ones(pool):
                pool ^= 1 << j
                visit(U | 1 << j, pool, k+1, alive & avoid[j])

    visit(0, ((1 << n)-1) ^ S, 0, (1 << len(P))-1)
    if total != sum(comb(n, i) for i in range(h+1)):
        raise RuntimeError("incomplete damage domain")
    X, D, L = arg
    return best, dict(X=list(ones(X)), D=list(ones(D)), L=list(ones(L)),
                      c=best + L.bit_count()), total, exceptional


def graph(data):
    if type(data) is not dict or set(data) != {'n', 'zero', 'r', 'h', 'edges'}:
        raise ValueError("expected n, zero, r, h, edges")
    n, z, r, h = (data[k] for k in ('n', 'zero', 'r', 'h'))
    if not (all(type(t) is int for t in (n, z, r, h)) and
            0 <= z < n and 2 <= r < n and 0 <= h < r):
        raise ValueError("bad n, zero, r or h")
    if type(data['edges']) is not list:
        raise ValueError("edges must be a list")
    adj = [0]*n
    for e in data['edges']:
        if not (type(e) is list and len(e) == 2 and
                all(type(t) is int and 0 <= t < n for t in e)):
            raise ValueError("bad edge")
        i, j = e
        if i == j or (adj[i] >> j) & 1:
            raise ValueError("loop or repeated edge")
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj, z, r, h


def digest(rows):
    return sha256(''.join(f'{x}\n' for x in rows).encode()).hexdigest()


def verify(data, expected=None):
    adj, z, r, h = graph(data)
    n = len(adj)
    S = adj[z]
    edges = []
    for i in range(n):
        if adj[i].bit_count() != r:
            return dict(status='STRUCTURE', degree=[i, adj[i].bit_count()])
    for i, j in combinations(range(n), 2):
        common = adj[i] & adj[j]
        if (adj[i] >> j) & 1:
            if common:
                return dict(status='STRUCTURE', triangle=[i, j, next(ones(common))])
            edges.append((1 << i) | (1 << j))
        elif not common:
            return dict(status='STRUCTURE', far=[i, j])
    try:
        tops = supports(adj, r)
    except TooLarge as err:
        return dict(status='STRUCTURE', independent=err.args[0])
    A = [t for t in tops if not t & (1 << z)]
    B = [t for t in tops if t & (1 << z)]
    P = [t for t in A if (t & S).bit_count() == 1]
    rows = eligible(adj, S, A, h)
    if expected is not None and rows != sorted(expected):
        raise ValueError("eligible domain mismatch")
    if S not in A or S not in rows or len(set(rows)) != len(rows):
        raise RuntimeError("internal domain error")
    cheapest = {}
    table = []
    costs = Counter()
    misses = disjoint(B, n)
    fail_i = fail_ii = None
    for X in sorted(rows, key=lambda X: (X.bit_count(), X)):
        E = sum(1 << k for k, e in enumerate(edges) if e & X == e)
        e = E.bit_count()
        x = X & ~S
        costs[e] += 1
        if e > h:
            raise RuntimeError("internal cost error")
        if x.bit_count() > e and fail_i is None:
            fail_i = dict(X=list(ones(X)), x=list(ones(x)), e=e)
        cheapest[x] = min((e, X), cheapest.get(x, (h+1, 0)))
        missed = (1 << len(B)) - 1
        for j in ones(X):
            missed &= misses[j]
        table.append((E, missed, X))
    pairs = 0
    for (E, b, X), (F, c, Y) in combinations_with_replacement(table, 2):
        if (E | F).bit_count() <= h:
            pairs += 1
            if not b & c and fail_ii is None:
                fail_ii = dict(X=list(ones(X)), Y=list(ones(Y)),
                               union=(E | F).bit_count())
    gap, worst, domain, exceptional = loss(adj, S, P, h, cheapest)
    tests = {'i': fail_i, 'ii': fail_ii, 'iii': worst if gap < 0 else None,
             'relaxed': worst if gap+r-h <= 0 else None}
    return dict(status='COMPLETE', n=n, zero=z, r=r, h=h,
                graph_sha256=digest(adj), supports=[len(A), len(B), len(P)],
                supports_sha256=digest(tops), eligible=len(rows),
                eligible_sha256=digest(rows), by_cost=[costs[j] for j in range(h+1)],
                pairs=pairs, damage_sets=domain, excessive_loss=exceptional,
                min_c_minus_loss=gap, relaxed_margin=gap+r-h, minimum=worst,
                failures=tests, first=next((t for t in tests if tests[t]), None))


def unique(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate field")
    return dict(pairs)


def read_json(path):
    with open(path, encoding='utf8') as f:
        return json.load(f, object_pairs_hook=unique)


def encode(data):
    return json.dumps(data, sort_keys=True, allow_nan=False)


def stop(*_):
    raise TimeoutError("time limit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('--seconds', type=int, default=180)
    parser.add_argument('--eligible', help="check decimal masks, any order")
    parser.add_argument('--check', help="recompute and compare JSON result")
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, stop)
    try:
        if args.seconds <= 0:
            stop()
        signal.alarm(args.seconds)
        expected = None
        if args.eligible:
            with open(args.eligible, encoding='ascii') as f:
                expected = [int(t) for t in f.read().split()]
        result = verify(read_json(args.input), expected)
        if args.check and encode(result) != encode(read_json(args.check)):
            raise ValueError("result mismatch")
        if expected is not None and result['status'] != 'COMPLETE':
            raise ValueError("eligible domain unavailable")
        signal.alarm(0)
        print(encode(result))
    except (TimeoutError, MemoryError, RecursionError, KeyboardInterrupt) as err:
        print(encode(dict(status='UNKNOWN', reason=type(err).__name__)))
        return 2
    except (OSError, ValueError) as err:
        print(encode(dict(status='REJECTED', reason=str(err))))
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
