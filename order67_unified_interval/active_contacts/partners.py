"""Terminal partner prices. Run with Python 3 and assertions enabled."""
from collections import Counter
import csv
from functools import lru_cache
import io
import json

from contacts import BASE
from exterior import core
from stability import Ledger, ceil, score
from verify import deletion_table


def choices(a, E):
    """Guaranteed number of terminal partners after any first deletion."""
    assert 27 <= a <= 34 and 38 <= E <= 54
    return 3 if E <= 44 else 1 if E <= 50 else 0


def cuts(L):
    assert 0 <= L <= 6
    if L == 0:
        yield 0, 0, 0, 0
    if L <= 2:
        yield 1, 9 if L == 2 else 5, 11, 2
    yield 2, 12, None, None


def loss(a, b, h, p, q):
    N = 67-a
    return (core(a, 2, 1, b, h, p, q) + (N-10)*q + (N+4)*(h-q)
            + (2*N-16)*p + 2*N*(b-p))


@lru_cache(None)
def coefficients(a, d, b, k, p, q):
    A, h = int(k > 0), d-b
    row = {'oneRoot': core(a, 1, A, b, h, p, q),
           'starO': -int(not A and h > 0 and (q < 4 or h > q+1)),
           'pureCase': -int(not A and h > 0),
           'maxC': -int(not A)*q}
    N = 67-a
    cost = (row['oneRoot'] + (N-10)*q + (N+4)*(h-q)
            + (2*N-16)*p + (2*N-4)*(b-p))
    for w in range(540, 1201, 20):
        row[f'solo{w}'] = row['oneRoot'] + A*max(0, w-cost)
    total = 0
    terms = []
    for i, j, count in ((1, 0, p), (0, 1, q), (0, 0, a-A-p-q)):
        assert count >= 0
        if not count:
            continue
        v = b-i, h-j, p-i, q-j
        total += count * core(a, 2, A, *v)
        if A and q-j >= 8:
            terms.append((count, q-j, loss(a, *v)))
    for m in (1, 3):
        for w in range(640, 1301, 20):
            discount = sum(n * (45//{8: 9, 9: 5}.get(r, m)) * max(0, w-cost)
                           for n, r, cost in terms)
            row[f'pair{m}_{w}'] = 45*(total-w*A) + discount
    return row


def check_local():
    """Every possible endpoint before its first or second incident loss."""
    a = 30  # the dependence on N is exactly N times lost width
    N = 67-a
    count = 0
    for j in (1, 2):
        for A in (0, 1):
            for d in range(6, 14):
                for b in range(d+1):
                    h = d-b
                    if 0 < h < 5 or h < 8*A:
                        continue
                    for p in range(b+1):
                        for q in range(8*A, h+1):
                            for i, l in [(0, 0), (0, 1), (1, 0)]:
                                if i+l >= j or p < i or q < l:
                                    continue
                                init = core(a, j, A, b-i, h-l, p-i, q-l)
                                if A:
                                    assert init >= (N-10)*(2*(b-i)+h-l)
                                for u in (0, 1):
                                    v = 1-u
                                    if p < i+u or q < l+v:
                                        continue
                                    final = core(a, j, A, b-i-u, h-l-v, p-i-u, q-l-v)
                                    minimum = ((N+4, 2*N-4), (N-10, 2*N-16))[A][u]
                                    if j == 2:
                                        minimum = ((N+4, 2*N), (N-10, 2*N-16))[A][u]
                                    assert init-final >= minimum
                                    count += 1
    print('Checked endpoint costs', count)
    for a in range(27, 35):
        for E in range(38, 51, 2):
            for s in range(1, a-25+1):
                drop = 8*s - 2*(s*s//3)
                assert E-drop <= 42
                t = a-s
                if choices(a, E) == 3 and t > 25:
                    assert E-drop <= 36
                    assert 8*t-4*(E-drop) > 26+(t-2)*min(2, t-26)


def light_cap(a, E, k):
    """No common vertex. Every light R-neighbour disappears with this vertex."""
    return max([s-1 for s in range(1, a-24)
                if E-8*s-2*(k-8)+2*(s*s//3) >= 16] + [0])


def many(a, E):
    """Lower bound capped at nine, using the residual support."""
    assert 28 <= a <= 32 and E in (44, 46)
    result = 9
    for s in range(1, a-24):
        t = a-s
        u = E-8*s+2*(s*s//3)
        if u < 16 or t == 25:
            continue
        assert u <= 38
        j = min(t-26, 2)
        need = (8-j)*t-4*u
        bound = max(1, -((-need)//(10-j)))
        if t == 28 and u == 36:
            assert bound == 3
            bound = 4  # the equality case in Partners.md
        result = min(result, bound)
    return result


@lru_cache(None)
def stronger(a, E, d, b, k, p, q):
    """Use only with c=0 and no common vertex."""
    A, h = int(k > 0), d-b
    m = many(a, E)
    terms = []
    total = 0
    for i, j, n in ((1, 0, p), (0, 1, q), (0, 0, a-A-p-q)):
        if n == 0:
            continue
        v = b-i, h-j, p-i, q-j
        total += n*core(a, 2, A, *v)
        if A and q-j >= 8:
            cost = loss(a, *v) + 2*max(0, k-j-light_cap(a, E, k))
            mult = max(m, {8: 9, 9: 5}.get(q-j, 1))
            assert 2520 % mult == 0
            terms.append((n, 2520//mult, cost))
    return {f'tight{w}': 2520*(total-w*A) + sum(n*r*max(0, w-v)
            for n, r, v in terms) for w in range(760, 1121, 4)}


def two_costs(a):
    """For E=D=52 and no common vertex the first choice can have k<=11."""
    assert a in (31, 32)
    assert 8*(a-13) > (a-26)*13
    first = min(loss(a, 13-k, k, p, k)
                for k in range(8, 12) for p in range(14-k))
    second = min(loss(a, 13-k-i, k-j, p-i, k-j)
                 for k in range(8, 14) for p in range(14-k)
                 for i, j in ((0, 0), (1, 0), (0, 1)) if i <= p and k-j >= 8)
    assert (first, second) == {31: (910, 744), 32: (880, 720)}[a]
    return first+second


def finish(C, H, E, zero_line, pair):
    """Two integer prices, conditional on the existence of a common vertex."""
    a = C.a
    assert H+a == 67 and E in (44, 46, 52)
    C.rhs.update(maxC=0, pureCase=0)
    selected = [D for D in C.state[E] if ceil(score(zero_line, H, D, 0, None)) <= 75]
    assert selected
    if E == 52:
        assert selected == [52]
        C.rhs['both'] = two_costs(a)
    y, z = pair
    assert not any(k.startswith(('tight', 'both', 'few')) for k in y)
    assert not any(k.startswith(('solo', 'oneRoot', 'few')) for k in z)
    for prices in pair:
        assert all(k.startswith(f'pair{choices(a, E)}_') for k in prices if k.startswith('pair'))
    for k in list(C.rows):
        if k.startswith(('tight', 'both')):
            del C.rows[k]
    for idx, tag in enumerate(C.tags):
        if tag[0] != 'v':
            continue
        _, d, b, k, p, q, _ = tag
        if E == 52:
            C.rows['both'].append((idx, core(a, 2, int(k > 0), b, d-b, p, q)))
        else:
            for key, v in stronger(a, E, d, b, k, p, q).items():
                if v:
                    C.rows[key].append((idx, v))
    for prices in pair:
        line = C.evaluate(E, prices)
        assert all(ceil(score(line, H, D, 0, None)) >= 76 for D in selected)
    return many(a, E) if E != 52 else 0


def replay(data, prices, final, write=False):
    """Evaluate each branch at every allowed D, including previously rejected D."""
    check_local()
    with (BASE/'stability.csv').open() as f:
        prev = list(csv.reader(f))[1:]
    groups = [(H, a, E, X) for H, a, E, j, X in
              (map(int, row) for row in prev) if X <= 76 and E != 14]
    assert len(prev) == 1165 and len(groups) == 96
    assert {a for H, a, E, X in groups} == set(range(27, 35))
    seen, extra, out = set(), set(), []
    for a in range(27, 35):
        C = Ledger(data, a)
        for index, tag in enumerate(C.tags):
            if tag[0] == 'v':
                for k, val in coefficients(a, *tag[1:-1]).items():
                    if val:
                        C.rows[k].append((index, val))
        C.rhs['oneRoot'] = 8*(2*(67-a)-20)
        for w in range(540, 1201, 20):
            C.rhs[f'solo{w}'] = w
        for H, a1, E, old in groups:
            if a1 != a:
                continue
            m = choices(a, E)
            bounds = ['']*3
            for t, c, cap, count in cuts(67-H-a):
                key = f'{H},{a},{E},{t}'
                seen.add(key)
                y = prices[key]
                assert not any(k.startswith(('few', 'tight', 'both')) for k in y)
                assert E <= 42 or ('oneRoot' not in y and not any(k.startswith('solo') for k in y))
                assert all(k.startswith(f'pair{m}_') for k in y if k.startswith('pair'))
                if cap is None:
                    assert not set(y).intersection(('maxC', 'starO', 'pureCase'))
                else:
                    C.rhs.update(maxC=-cap, pureCase=-count)
                line = C.evaluate(E, y)
                if t == 0:
                    zero_line = line
                raw = min(ceil(score(line, H, D, c, None)) for D in C.state[E])
                bounds[t] = min(4*H+1, raw)
            lo = max(old, min(v for v in bounds if v != ''))
            assert lo >= 75, (H, a, E, lo)
            j = ''
            if lo == 75:
                assert bounds[0] == 75 and min(bounds[1:]) >= 76
                key = f'{H},{a},{E}'
                extra.add(key)
                j = finish(C, H, E, zero_line, final[key])
                lo = 76
            out.append([H, a, E, old, m, *bounds, j, lo])
    assert set(prices) == seen and set(final) == extra and len(extra) == 9
    table = io.StringIO()
    w = csv.writer(table, lineterminator='\n')
    w.writerow(['H', 'a', 'E', 'previous', 'partners', 'c0', 'c5_11', 'c12_up', 'refined_partners', 'X_min'])
    w.writerows(sorted(out))
    path = BASE/'paired_bounds.csv'
    if write:
        path.write_text(table.getvalue())
    else:
        assert table.getvalue() == path.read_text()
    print('Checked', len(seen)+2*len(extra), 'integer prices. Updated bounds', sorted(Counter(
          row[-1] for row in out).items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay(deletion_table(), **json.loads((BASE/'Partners.json').read_text()))
