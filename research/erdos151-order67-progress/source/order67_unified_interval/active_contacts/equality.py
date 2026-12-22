"""Replay the old equality records and the H=43 interface against Stability.json."""
import csv
import io
import json
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path

from stability import BASE, Ledger, bound, ceil, deletion_table

sys.path.insert(0, str(BASE.parent/'integration'))
import family


def rows(name):
    with (BASE/(name+'.csv')).open() as f:
        for r in csv.DictReader(f):
            yield {k:int(v) for k,v in r.items()}


def bits(m):
    return [u for u in range(m.bit_length()) if m >> u & 1]


def old(path):
    # Apply the 99c1335 integration filters. Only the equality and 43
    # slices need expensive family checks, since the X floor is monotone.
    limits = {(r['H'],r['a']):r for r in rows('joint')}
    floors = {(r['H'],r['a'],r['E']):r['X_min'] for r in rows('excess')}
    roster = family.read33()
    with Path(path).open() as f:
        for line in f:
            z = json.loads(line)
            H,a,E,e,D = (z[k] for k in ('H','a','E','e','D'))
            v = limits[H,a]
            if H == 34 and E > 50:
                continue
            if E > v['E_max'] or e > v['e_max'] or D > v['D_max']:
                continue
            if D-E > v['Dextra_max'] or e-E > 2*v['extraAA_max']:
                continue
            z['X'][0] = max(z['X'][0], v['X_min'], floors[H,a,E])
            if H != 43 and z['X'][0] > 67:
                continue
            z['P'][0] = max(z['P'][0], v['P_min'])
            for b in ('11','12','13'):
                k = b+('_max' if b == '13' else '_min')
                z['pure']['pop'+k] = (min if b == '13' else max)(
                    v['P'+k],z['pure']['pop'+k])
            xs = family.screen(z,roster)
            if xs and (H == 43 or min(x[1] for x in xs) <= 67):
                yield z,xs


@cache
def histograms(H, a, E, D, e, u, t, boundary, pl, ph, b0, c0, nmax):
    # Exact four large pure counts at X=67 in the family relaxation.
    r = 67-a-H
    aa = min(family.AMBIENT[a-24]-e,5*a-e-u-boundary)
    debt = D+t
    internal = min(5*(67-H)-debt,aa+2*(5*r-t))
    hist = set()
    for n,x,d,w,m in family.prices_by_count(H,a,E,debt,internal,t):
        if n > nmax or x < 67:
            continue
        for C in range(max(n,c0), min(n+d,w,ph)+1):
            for B in range(max(C,b0), min(C+m,w,ph)+1):
                P = 67-n-B-C
                if max(B,pl) <= P <= ph and 67-P >= family.YMIN[H-33]:
                    hist.add((P-B,B-C,C-n,n))
    return tuple(sorted(hist))


def table(name, header, records, write):
    s = io.StringIO()
    csv.writer(s,lineterminator='\n').writerows([header.split()]+sorted(records))
    if write:
        (BASE/name).write_text(s.getvalue())
    else:
        assert s.getvalue() == (BASE/name).read_text(), name


def run(path, data, write=False):
    prices = json.loads((BASE/'Stability.json').read_text())
    groups = defaultdict(list)
    for z,xs in old(path):
        groups[z['a']].append((z,xs))
    eq, hi, distributions = [], [], set()
    counts = Counter()
    for a in sorted(groups):
        C = Ledger(data,a)
        lines = {}
        for z,xs in groups[a]:
            H,E,D,e,j = (z[k] for k in ('H','E','D','e','j'))
            assert E in (20,22,24) if H == 43 else E == 14
            if E not in lines:
                lines[E] = [C.evaluate(E,p) for p in prices[str(a)][str(E)]]
            m = z['slack_mask']
            f = z['defect_mask']
            k0,k1 = z['K_range']
            prefix = (H,a,E,D,e,(e-E)//2,j,m,f,k0,k1)
            possible = {}
            for u in bits(m):
                c = D-e-u
                assert c >= 0
                n = bound(lines[E],a,H,D,c)
                if n is not None:
                    possible[c] = ceil(n)
            if H == 43:
                lo,up = min(x[1] for x in xs),max(x[2] for x in xs)
                n = max(lo,min(possible.values())) if possible else 4*H+1
                hi.append(prefix+(lo,up,n))
                continue
            assert j == 1 and z['critical_orders'] == [a]
            pure = z['pure']
            dist = histograms(H,a,E,D,e,min(bits(m)),min(bits(f)),k0,
                              *z['P'],pure['pop11_min'],pure['pop12_min'],pure['pop13_max'])
            assert all(any(k == t[3] and lo <= 67 <= up for k,lo,up in xs) for t in dist)
            distributions.update(dist)
            counts[H,a,'records'] += 1
            counts[H,a,'hist'] += len(dist)
            for u in bits(m):
                c = D-e-u
                n = possible.get(c,0)
                assert not n or n > 67
                counts[H,a,'choices'] += 1
                counts[H,a,'boundary' if not n else 'prices'] += 1
                eq.append(prefix+(u,c,n,dist))
    assert len(hi) == 195
    assert len({r[:4] for r in hi}) == 103
    for H,a,n in [(36,25,70),(36,26,37),(37,25,52),(37,26,20),(38,25,29)]:
        assert counts[H,a,'records'] == n
        print(H,a,*[counts[H,a,k] for k in ('records','hist','choices','boundary','prices')])
    assert sum(v for (*_,k),v in counts.items() if k == 'records') == 208
    header = 'H a E D e i j slack_mask defect_mask boundary_low boundary_high'
    ids = {t:i for i,t in enumerate(sorted(distributions))}
    masks = {dist:hex(sum(1 << ids[t] for t in dist)) for dist in set(r[-1] for r in eq)}
    print(len(eq),'crossing cases,',len(ids),'distinct histograms')
    table('equality.csv',header+' u c X_min histogram_mask',
          [r[:-1]+(masks[r[-1]],) for r in eq],write)
    table('histograms.csv','id n10 n11 n12 n13',[(i,*t) for t,i in ids.items()],write)
    table('pressure43.csv',header+' X_old X_max X_min',hi,write)
    for E in (20,22,24):
        g = [r for r in hi if r[2]==E]
        print('H=43 E',E,len(g),min(r[-1] for r in g),max(r[-1] for r in g),
              sum(r[-1]>r[-2] for r in g),'excluded')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    run(sys.argv[1], deletion_table())
