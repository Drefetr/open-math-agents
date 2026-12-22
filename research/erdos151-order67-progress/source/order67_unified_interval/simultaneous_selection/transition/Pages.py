"""Independent endpoint rows for the last zero-crossing book. See Pages.md."""
import json
from collections import Counter
from Layer import pay
from Two import sharpen, exact_book, O, output, read, HERE, compute


def endpoint():
    M = exact_book(1372, 4)
    rows, M.cols = M.cols, []
    for v, z, c in rows:
        if v[0] == 'vertex':
            _, d, b, t, k, active, r, j, s = v
            l = b - t - r
            if l >= 2 or (l and s):
                continue
            if not active and b < 6:
                assert d == 10 and b == 5 and s == 1
                if k != 4:
                    continue
                floor = 4 * O.T[60]
                if not r:
                    floor = min(floor, 18 + 4 * O.T[59])
                c['u'] = 1358 - 24 - floor
            else:
                c['u'] = -2 * l * (b + d if active else 2 * b)
        M.add(v, z, c)
    M.keys.append('u')
    P = json.loads((HERE/'Pages.json').read_text())
    results = compute(M, P)
    selected = {k:z for k,z in results.items() if k[1] == 18 and k[2] <= 20}
    print('Book', selected, flush=True)
    assert len(selected) == 3 and max(selected.values()) < 0
    return selected


def positive(U):
    from Two import level
    from Layer import reprice
    M = level(U)
    reprice(M, M.cols, 0, 0)
    rows, M.cols = M.cols, []
    zero = {}
    for v, z, c in rows:
        if v[0] == 'vertex':
            _, d, b, t, k, active, r, j, s = v
            l = b - t - r
            if l >= 2 or (l and s):
                continue
            if active and s == 0:
                zero[v[:-1]] = c.copy()
            if active and s == 2:
                a = zero[v[:-1]]
                sums = {i: a.get(i,0) + c.get(i,0) for i in a.keys() | c.keys()}
                assert all(val % 2 == 0 for val in sums.values())
                M.add(v[:-1]+(1,), z, {i:val//2 for i,val in sums.items()})
            if b < 6 and not active:
                c['common'] = k
            elif s == 2:
                c['common'] = -2
                c['bookmin'] = 1
                c['bookmax'] = -1
            if b >= 6 and s == 1 and d-b == j+1:
                c['uses'] = -1
        M.add(v, z, c)
    M.keys = sorted(set(M.keys)|{'common','bookmin','bookmax'}, key=str)
    return M


def allowed(v, lo, hi):
    if v[0] != 'vertex' or v[2] >= 6 or v[5]:
        return True
    _, d, b, t, k, active, r, j, s = v
    return k >= lo and (k != d-b-1 or lo == 1 or k <= hi)


def split():
    prices = json.loads((HERE/'PairPrices.json').read_text())
    caps = {int(v['D']):int(v['W_cap']) for v in read('Layer')
            if (v['a'],v['e']) == ('32','18')}
    scores = {}
    for U in sorted({int(name.split('_')[0]) for name in prices}):
        M = positive(U)
        base = M.cols
        for name, P in prices.items():
            bound, lo, hi = map(int, name.split('_'))
            if bound != U:
                continue
            assert 1 <= lo <= hi <= 12
            M.cols = [row for row in base if allowed(row[0],lo,hi)]
            M.rhs.update(bookmin=lo,bookmax=-hi)
            vals = compute(M, P)
            print(name, [vals[32,18,D] for D in range(20,26)],flush=True)
            for D in range(20,26):
                if caps[D] <= U:
                    for n in range(lo,hi+1):
                        scores[D,n] = min(vals[32,18,D],scores.get((D,n),10**25))
        del M, base
    return scores


def small(U, adj, ep, lower=2, cap=3):
    M = sharpen(U, adj, lower)
    old, M.cols = (M.cols, [])
    for v, z, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, f, r, j, s = v
            h = d - b
            if adj and (b - t - r >= 2 or (b - t - r and s)):
                continue
            if b >= 6 and h and (not (adj and s == 2 and (h == 2 or (ep and h == 3 and (j == 1))))):
                continue
            opts = []
            if f:
                if h - j > 2 + ep:
                    continue
                opts = [(b, h0, j) for h0 in range(j, h + 1)]
            elif b >= 6:
                c['special'] = j
                opts = [(b, 2, 1)] if j else [(b, 0, 0)]
            else:
                if j > cap - ep:
                    continue
                if not adj and h != j:
                    continue
                opts = [(b + adj, m + n, m) for m in range(j + 1) for n in range(ep + 1)]
            vals = [pay(32, f, bb, hh, r, jj, 18) for bb, hh, jj in opts if bb + hh <= 13]
            c['loose'], c['outer'] = map(max, zip(*vals))
        M.add(v, z, c)
    M.rhs['special'] = ep
    M.eq.add('special')
    M.rhs['cutupper'] = -cap
    M.keys = sorted(set(M.keys) | {'special', 'loose', 'outer'}, key=lambda k: (k not in M.eq, str(k)))
    return M


def small_cut():
    prices = json.loads((HERE/'SmallPair.json').read_text())
    result = {}
    for adj, ep in [(0,0), (1,0), (1,1)]:
        M = small(1372, adj, ep)
        nums = compute(M,prices[str(adj)+str(ep)])
        for d in range(20,24):
            assert nums[32,18,d] < 0
            result[d,adj,ep] = nums[32,18,d]
        print('Small', adj, ep, max(result[d,adj,ep] for d in range(20,24)),flush=True)
    output('SmallPair',[dict(D=d,adj=adj,special=ep,numerator=z)
                        for (d,adj,ep),z in sorted(result.items())])
    return {d:max(z for (x,_,_),z in result.items() if x==d) for d in range(20,24)}


def replay():
    book = endpoint()
    scores = split()
    small_bounds = small_cut()
    rows = []
    # Only a nonnegative alternative from Two can still be realized.
    for row in read('Two'):
        z = int(row['numerator'])
        if z < 0:
            continue
        a, e, d = k = tuple(int(row[x]) for x in ('a','e','D'))
        assert a == 32 and e == 18
        case = row['case']
        if case == 'book4':
            rows.append(dict(a=a, e=e, D=d, case=case, K='', numerator=book[k]))
        elif case == 'adj0_lambda0':
            rows.append(dict(a=a, e=e, D=d, case=case, K='', numerator=z))
        else:
            assert case == 'adj1_lambda0'
            for n in range(1,13):
                rows.append(dict(a=a, e=e, D=d, case=case, K=n,
                                 numerator=min(z, scores.get((d,n), z))))
    output('Pages',rows)
    orig = read('Original4')
    parents = 0
    for v in orig:
        v['pages_numerator'] = ''
        if v['outcome'] != 'open':
            continue
        if int(v['a']) == 32:
            d = int(v['D0'])
            worst = max(r['numerator'] for r in rows if r['D'] == d)
            if 20 <= d <= 21:
                worst = max(book.get((32,18,d), -10**25), small_bounds[d])
            v['pages_numerator'] = str(worst)
            if worst < 0:
                v.update(outcome='Pages',E='',H1='',m='',m0='')
                continue
            assert int(v['e0']) == 18 and 22 <= d <= 23
            # Normalization never creates a marked crossing.
            v['m0'] = '|'.join(x for x in v['m0'].split('|') if int(x) >= 4)
            assert v['m0']
        parents |= 1 << int(v['id'])
    routes = []
    keys = set()
    for v in read('Routes4'):
        mask = int(v['parent_bits'],16) & parents
        if not mask:
            continue
        if v['a']=='32':
            v['m0'] = '|'.join(x for x in v['m0'].split('|') if 4<=int(x)<=5)
            if not v['m0']:
                continue
        v.update(parent_bits=hex(mask),parents=mask.bit_count())
        keys.add(tuple(v[k] for k in ['H','a','E','D']))
        routes.append(v)
    states = read('States4')
    for v in states:
        if v['outcome']=='open' and tuple(v[k] for k in ['H','a','E','D']) not in keys:
            v['outcome']='Pages'
    output('Original5',orig)
    output('Routes5',routes)
    output('States5',states)
    alive = [v for v in orig if v['outcome']=='open']
    print('Open',len(alive),len(keys),len(routes))
    print('a=32',[(v['D0'],v['m0'],v['H1']) for v in alive if v['a']=='32'])
    print('H',sorted(Counter(k[0] for k in keys).items()))
    print('e0',sorted(Counter(v['e0'] for v in alive).items()))
    print('X0',min(int(v['X0_min']) for v in alive))
    print('X1',min(int(v['X_min']) for v in routes))


if __name__ == '__main__':
    replay()
