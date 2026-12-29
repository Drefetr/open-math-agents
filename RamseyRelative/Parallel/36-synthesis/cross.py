"""Cross-check 25, 26, 27, 29 and 35 on all orders certified by 33, plus 30."""
from pathlib import Path
import sys
import subprocess
import io
import json
from collections import Counter
from contextlib import redirect_stdout

PARENT = Path(sys.argv[1]).resolve()
HERE = Path(__file__).resolve().parent
src = PARENT / '33-search'
sys.path.insert(0, str(src))
from host import free, bits, pack, require
from verify import check, load, CUT, replay, ranks


def centres(g, P, a, z, D):
    # 26 section 2, using one specified top cover L = D.
    y, v = D & ~a, D & a
    Q = P & ~(a | z | v)
    for i in bits(D):
        Q &= ~g[i]
    closed = {i: g[i] | 1 << i for i in bits(Q)}
    for i in closed:
        tail = [j for j in closed if j > i and not closed[i] & closed[j]]
        for j in tail:
            for k in tail:
                if k > j and not closed[j] & closed[k]:
                    return [a, y | 1 << i | 1 << j, z, g[i] | 1 << j,
                            v | 1 << k, g[j] | 1 << i, g[k]]


def supports(g, P, deck, rows, counts, normalized=False):
    a, y, z, u, v, w, t = rows
    B, K = v | t, u | w
    top, near, lower = deck.values()
    require(all(not r & ~P and free(g, r) for r in rows), 'illegal')
    require(not (y & (a | z | t) or B & K or z & v), 'pins')
    require(all(i & B and i & K for i in top), 'two covers')
    require(all(i & K or (i & a and i & z and i & y) for i in near), 'K near')
    require(all(i & (a | B) for i in near), 'B near')
    require(all(i & (a | z | K) for i in lower), 'K lower')
    active = [i for i in top if not i & y]
    require(all(i & u and i & v and i & w and (i & K).bit_count() >= 2
                for i in active), 'colours')
    require(not v & (z | K) and not t & (y | K), 'last domain')
    need = active + [i for i in top if not i & t] + [i for i in near if not i & (a | t)]
    require(all(i & v for i in need), 'last demands')
    if normalized:
        return
    counts.update(['witness'])
    for key, cond in [('empty-last', not need), ('dup-B', v & t), ('dup-K', u & w),
                      ('pin-T', z & B), ('pin-V', y & B), ('empty-active', not active)]:
        if cond:
            counts[key] += 1
    iso = lambda S: pack(i for i in bits(S) if not g[i] & S)
    require(not (v & t & ~iso(B) or u & w & ~iso(K)), 'shared edge')
    vv = v | (iso(B) & ~z)
    both = iso(K)
    norm = [a, y, z, u | both, vv, w | both, t & ~vv]
    supports(g, P, deck, norm, counts, True)
    require(not vv & norm[6] and (norm[3] & norm[5]) == both, 'normal form')


def audit(h, s, deck, proofs):
    g, shores, H = h['sides'][s]
    C, P = h['cap'], h['P']
    E = H[h['p']] & P
    for d, ordered in enumerate(shores):
        for o in (0, 1):
            a, z = ordered[::1-2*o]
            key = f'{s}/{d}/{o}/'
            x = h['shores'][d][o]
            D, = [H[j] & P for j in h['shores'][1-d] if not H[x] >> j & 1]
            by = {k[len(key):]: val for k, val in proofs.items() if k.startswith(key)}
            for k, val in by.items():
                if 'rows' not in val:
                    continue
                rows = val['rows']
                if k == 'repeat':
                    aa, aa2, zz, y, v, r, l = rows
                    require((aa, aa2, zz) == (a, a, z) and not (y | v) & (a | z)
                            and not ((r | l) & a or r & l), 'repeat domain')
                    require(all(i & (y | v) for i in deck[C-1]), 'outside')
                    demand = [i for i in deck[C-1] if not i & y or not i & v]
                    demand.extend(i for i in deck[C-2] if not i & (y | v))
                    require(all(i & r and i & l for i in demand), 'repeat 29')
                else:
                    supports(g, P, deck, rows, counts)
            triple = centres(g, P, a, z, D)
            if triple:
                replay({'rows': triple}, g, P, P, 7, CUT, {0:a, 2:z}, ranks(C, CUT), deck)
                supports(g, P, deck, triple, counts)

            def price(limited):
                # Negative lower bounds were replayed by verify.check on these very orders.
                for n, k in enumerate(['zero', 'E1' if limited else 'one',
                                       'priceE' if limited else 'price']):
                    if k in by and 'rows' in by[k]:
                        t = by[k]['rows'][6]
                        require(t.bit_count() == n and (not limited or not t & ~E), 'optimum')
                        return n
                    require(k in by and 'no' in by[k], 'missing lower bound')
                raise ValueError('insufficient proof')
            result.append(f"{price(False)}{price(True)}" +
                          ('+' if 'rows' in by['repeat'] else '-') +
                          (str(triple[6].bit_count()) if triple else '.'))


print('order 000 001 010 011 100 101 110 111')
print('fields tau, tau_E, repeat, size T from 26 using D (. if no such triple)')
counts = Counter()
total = Counter()
for name in ('edge', 'cycle5', 'overlap', 'pair', 'pair2', 'pack', 'two', 'eight', 'pentagon'):
    if name == 'pentagon':
        data = json.loads(subprocess.check_output([sys.executable, '-B', str(HERE/'pentagon.py')]))
        cert = load(HERE/'Pent.json')
    else:
        path = src if name in ('eight', 'pack', 'two') else PARENT/'21-search'
        data = load(path/'inputs'/('pair.json' if name == 'pair2' else name+'.json'))
        if name == 'pair2':
            for j in (160, 162):
                data['terminal'] += [j, j+1]
                data['edges'] += [[159, j], [j, j+1]]
                data['n'] += 2
                data['cap'] += 1
        cert = load(src/'proofs'/(name+'.json'))
    result = []
    with redirect_stdout(io.StringIO()):
        status = check(data, cert, audit)
    require(len(result) == 8 and '?' not in status.values(), 'incomplete')
    require(all(status[f'{s}/{k}'] == '+' for s in (0, 1)
                for k in ['whole', 'direct'] + ['type'+str(i) for i in range(1,10)]), 'other')
    total.update(status.values())
    print(name, *result, flush=True)
print('nine hosts', sorted(total.items()))
print('witness occurrences including centres, before normalizing', sorted(counts.items()))
