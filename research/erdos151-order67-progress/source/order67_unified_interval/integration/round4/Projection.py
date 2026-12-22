"""Stable H=42 join. Usage: python3 -B Projection.py OUTPUTDIR."""
import csv
import gzip
import io
import sys
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[2]
V3 = ROOT / 'integration/round3/v3'
KEY = 'E e D aa u m5 m6 m7'
RECORD = 'H a E D e j'


def read(path, columns):
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt', newline='') as f:
        for row in csv.DictReader(f):
            yield tuple(int(row[name], 0) for name in columns.split())


def save(out, name, fields, rows):
    def write(f):
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(fields.split())
        writer.writerows(rows)

    with (out / name).open('wb') as raw:
        if name.endswith('.gz'):
            with gzip.GzipFile('', 'wb', fileobj=raw, mtime=0) as z:
                with io.TextIOWrapper(z, encoding='ascii', newline='') as f:
                    write(f)
        else:
            with io.TextIOWrapper(raw, encoding='ascii', newline='') as f:
                write(f)


def low(m):
    assert m > 0
    return (m & -m).bit_length() - 1


def high(m):
    return m.bit_length() - 1


def bounds(m):
    return low(m), high(m), (m >> 67) & ((1 << 14) - 1)


def histograms(path):
    data = {}
    for *key, lo, hi, mask in read(path, KEY + ' Xmin Xmax Xmask'):
        E, e, D, B, u, f, g, h = key
        assert 16 <= E <= e <= 22 and E % 2 == e % 2 == 0
        assert min(B, u, f, g, h) >= 0
        assert 0 <= D-e-u <= 125-e-2*B-u
        assert bool(D-e-u) == bool(f+g+h)
        assert (lo, hi) == (low(mask), high(mask)) and lo >= E+63
        assert tuple(key) not in data
        data[tuple(key)] = mask
    return data


def saturation(key):
    E, e, D, B, u, f, g, h = key
    if B > 3:
        return None
    if B == 2 and 125-e-2*B-u < 100:
        return 'restore8'
    budget = 19770 + 102*B - 660*(e+2*B) - 450*u - 78*15
    if budget < 0 or 102*(D-e-u) > budget + 168*(f+g+h):
        return 'marked'
    if B == 3 and e == 22 and D != 22:
        return 'spokes'
    return None


def union(data):
    masks = defaultdict(int)
    for key, m in data.items():
        masks[key[:3]] |= m
    return dict(masks)


def states(data):
    return {(E, D) for E, e, D, *_ in data}


def measure(data):
    p = union(data)
    return (len(states(data)), len(p), len(data), sum(m.bit_count() for m in data.values()),
            sum(m.bit_count() for m in p.values()), min(map(low, p.values())),
            max(map(high, p.values())), sum(m.bit_count() < high(m)-low(m)+1 for m in data.values()),
            sum(m >> (k[0]+63) & 1 for k, m in data.items()))


def filter42(out):
    v3 = histograms(V3 / 'Hist42.csv.gz')
    e20 = histograms(ROOT / 'hall/edge110/Survivors.csv')
    sat = {k: m for k, m in v3.items() if saturation(k) is None}
    remaining = {k for k in sat if k[1] == 22}
    assert {k[:5] for k in remaining} == {(E, 22, 22, 3, 0) for E in (16,18,20,22)}
    assert len(remaining) == 4 and all(sum(k[5:]) == 0 for k in remaining)
    capped = {k: m for k, m in sat.items() if k[1] < 22}
    assert all(k[1] == 20 and m == capped[k] for k, m in e20.items())
    assert len({k[2:] for k in e20}) == 196
    final = {k: m for k, m in capped.items() if k[1] != 20}
    final.update(e20)

    def ledger():
        for k, old in sorted(v3.items()):
            kept = final.get(k, 0)
            assert not kept & ~old
            if k not in sat:
                why = saturation(k)
            elif k not in capped:
                why = 'hall111'
            elif k[1] == 20:
                why = 'pass110' if kept else 'fail110'
            else:
                why = 'carry'
            assert why and (kept == old if why in ('carry', 'pass110') else kept == 0)
            yield *k, old, kept, why

    save(out, 'Masks42.csv.gz', KEY + ' input_Xmask retained_Xmask reason', ledger())
    exact = union(v3)
    assert sorted(read(V3 / 'Exact42.csv', 'E e D Xmask')) == sorted((*k, m) for k, m in exact.items())
    updated = union(final)
    assert all(m & ~exact[k] == 0 for k, m in updated.items())
    save(out, 'Exact42.csv', 'E e D Xmask', ((*k, m) for k, m in sorted(updated.items())))

    rows = []
    for stage, data, totals in [
        ('v3', v3, (122,256,16518,350299,8181)),
        ('saturation', sat, (113,221,16326,345960,7135)),
        ('hall111', capped, (112,217,16322,345800,6975)),
        ('edge110', final, (106,198,15652,330234,6645))]:
        assert measure(data)[:5] == totals
        print(stage, *totals)
        for e in ('all', 16, 18, 20, 22):
            for E in ('all', 16, 18, 20, 22):
                group = {k: m for k, m in data.items()
                         if E in ('all', k[0]) and e in ('all', k[1])}
                if group:
                    rows.append((stage, E, e, *measure(group)))
    save(out, 'Stages42.csv', 'stage E e states records histograms histogram_X record_X '
         'Xmin Xmax histograms_with_holes tight_histograms', rows)

    prior = {k: m for k, m in capped.items() if k[1] == 20}
    assert measure(prior)[:5] == (97,97,1258,31685,2859)
    assert measure(e20)[:5] == (78,78,588,16119,2529)
    lost = states(prior) - states(e20)
    assert (len(lost), len(lost & states(final))) == (19,13)
    print('e20', *measure(e20)[:5], 'lost states still supported at smaller e', len(lost & states(final)))
    print('reasons', sorted(Counter(row[-1] for row in ledger()).items()))
    stale = raised = lowered = 0
    fields = 'H ' + KEY + ' X Xmax'
    for H, *key, x, xmax in read(V3 / 'Joint3.csv.gz', fields):
        if H != 42:
            continue
        k = tuple(key)
        assert v3[k] >> x & 1
        if k[:3] in updated:
            stale += not (final.get(k, 0) >> x & 1)
            raised += low(updated[k[:3]]) > x
            lowered += high(updated[k[:3]]) < xmax
    assert (stale, raised, lowered) == (38,38,21)
    print('stale representatives, higher minima, lower maxima', stale, raised, lowered)
    return exact, updated


def counts(records):
    return len({k[:4] for k in records}), len({k[:3] for k in records}), len(records)


def reduced(out, exact, updated):
    old = {}
    for *key, lo, hi, near in read(V3 / 'Joint3.csv.gz', RECORD + ' X Xmax near'):
        k = tuple(key)
        assert k not in old
        old[k] = lo, hi, near
    assert counts(old) == (6011,367,35723)
    assert {k: v for k, v in old.items() if k[0] == 42} == {
        (42,25,E,D,e,1): bounds(m) for (E,e,D), m in exact.items()}
    # Never infer the existence of a replacement assignment from a displayed witness.
    new = {k: v for k, v in old.items() if k[0] != 42}
    for (E, e, D), m in updated.items():
        new[42,25,E,D,e,1] = bounds(m)
    assert counts(new) == (5995,366,35665)
    assert counts([k for k, (lo, _, _) in new.items() if lo == 77]) == (35,15,92)
    print('reduced', *counts(new), 'changed bounds', sum(old[k] != v for k, v in new.items()))
    save(out, 'Reduced.csv.gz', RECORD + ' Xmin Xmax near',
         ((*k, *v) for k, v in sorted(new.items())))

    report(out, old, new)
    return new


def report(out, old, new, interim=None):
    groups = defaultdict(list)
    for k in new:
        groups[k[:3]].append(k)
    save(out, 'Groups4.csv', 'H a E states records Xmin Xmax emax Dmax',
         ((*g, counts(keys)[0], len(keys), min(new[k][0] for k in keys), max(new[k][1] for k in keys),
           max(k[4] for k in keys), max(k[3] for k in keys)) for g, keys in sorted(groups.items())))
    lines = []
    stages = [('v3', old)]
    if interim is not None:
        stages.extend(interim)
    stages.append(('round4', new))
    for stage, catalogue in stages:
        for H in ['all', *range(34,43)]:
            group = {k: v for k, v in catalogue.items() if H in ('all', k[0])}
            lines.append((stage, H, *counts(group), min(v[0] for v in group.values()),
                          max(v[1] for v in group.values()), max(k[2] for k in group),
                          min(v[0]-k[2] for k, v in group.items())))
    save(out, 'Counts4.csv', 'stage H states groups records Xmin Xmax Emax min_X_minus_E', lines)


def signed(out, records):
    # Paired3 is imported, including all joint choices of t0, z and support.
    # Verify both marginals without treating the masks as a Cartesian product.
    origins = {i: (a, e0, D0, x0) for i, a, e0, D0, x0 in
               read(V3.parent / 'v1/Origins.csv', 'id a e0 D0 X0_min')}
    routes = defaultdict(list)
    seen = set()
    columns = ('transport id H a E D e c reverseH reverseD Xlo Xhi reverseLo reverseHi '
               'sumLo sumHi z0mask t0mask Xmask reverseXmask sumMask')
    for tr, i, H, a, E, D, e, c, R, F, l, h, r, t, p, q, z, b, x, y, s in read(V3 / 'Paired3.csv.gz', columns):
        assert tr not in seen and z and b and s
        seen.add(tr)
        oa, e0, D0, x0 = origins[i]
        assert oa == a and 26 <= a <= 31 and 16 <= E <= e <= e0 <= 20
        assert (low(s), high(s)) == (p, q) and l+r <= p <= q <= h+t
        for H1, D1, mask, lo, hi in ((H, D, x, l, h), (R, F, y, r, t)):
            assert 35 <= H1 <= 41 and D1 >= e+c
            v, w, near = records[H1,a,E,D1,e,1]
            assert (low(mask), high(mask)) == (lo, hi)
            assert v <= lo <= hi <= w and not bounds(mask)[2] & ~near
        row = (i, c, (H,a,E,D), (R,a,E,F), x0, l, r, p-2*E, q-2*E)
        routes[134-2*a-H-R].append(row)
        routes['all'].append(row)
    assert len(seen) == 53860 and set(routes) == {'all', *range(5)}
    rows = []
    for s in ['all', *range(5)]:
        group = routes[s]
        zero = [v for v in group if v[1] == 0]
        rows.append((s, len(group), len({v[0] for v in group}), len(zero), len({v[0] for v in zero}),
                     len({v[2] for v in group}), len({v[3] for v in group}),
                     *(min(v[j] for v in group) for j in (4,5,6,7)), max(v[8] for v in group)))
    assert rows[0][1:10] == (53860,92,42741,92,136,136,41,79,79)
    assert [v[-2] for v in rows[1:]] == [126,133,136,142,146]
    print('H0=33', *rows[0][1:])
    save(out, 'Signed4.csv', 's routes ids zero_routes zero_ids plus_states minus_states '
         'X0min plus_min minus_min min_sum_minus_2E max_sum_minus_2E', rows)


if __name__ == '__main__':
    output = Path(sys.argv[1]).resolve()
    output.mkdir(exist_ok=True, parents=True)
    signed(output, reduced(output, *filter42(output)))
