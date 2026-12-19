"""Exact replay on the Hall cap baseline. Optional final input is an external joint table."""
from collections import Counter, defaultdict
from hashlib import sha256
from functools import cache
import csv
import gzip
from pathlib import Path
import sys
from Prices import HERE, profiles, histogram_rows, histograms, scalar

ROOT = HERE.parents[1]
CLOSURE = ROOT / 'inactive_recurrence' / 'closure43'
sys.path.insert(0, str(CLOSURE))
import repay

if not __debug__:
    raise RuntimeError('Enable assertions')
TMP = Path(sys.argv[1])
KEY = ('H', 'a', 'E', 'D', 'e', 'j')


def read(path, digest=None):
    if digest:
        assert sha256(path.read_bytes()).hexdigest() == digest
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt') as file:
        return list(csv.DictReader(file))


def integers(v, keys):
    return tuple(int(v[x]) for x in keys)


def counts(keys):
    return len({k[:3] for k in keys}), len({k[:4] for k in keys}), len(keys)


def write(name, header, rows):
    with (TMP / name).open('w') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(header.split())
        writer.writerows(rows)


def coverage():
    # Repeat both local checks using their original integer implementation.
    for t in (607, 665):
        r = next(v for v in repay.read() if v.a == 25 and v.t == t)
        q = r._replace(g=0, lam=0)
        repay.check(q)
        s = min(repay.slack(q,d) for d in range(8,13))
        assert (s, q.N, q.L, 25*q.C+42*q.R, 8*q.penalty) == (
            (397, 0, 0, 17807, 200) if t == 607 else (455, 58, 0, 20185, 200))
    print('B=3 margin', 665*30+58*15-20185-600)


def example():
    p = (0,0,19,23,0)
    C, _, rows = next(v for v in profiles(TMP, 0) if v[1] == p)
    options = {t:(b,x) for t,b,x in histogram_rows(0,p,rows)}
    masses = [0]*5
    totals = [0]*10
    diagonal = [0]*5
    X = 0
    for v in read(HERE / 'Example.csv'):
        t = integers(v, 'k h0 h1 h2 h3 h4'.split())
        mult = int(v['count'])
        assert mult > 0
        b, x = options[t]
        masses[t[0]] += mult
        diagonal[t[0]] += mult*t[1+t[0]]
        totals = [a + mult*z for a,z in zip(totals,b)]
        X += mult*x
        if t[0] == 2:
            assert t[3] == 6
    assert tuple(masses) == p and not any(totals) and all(x%2 == 0 for x in diagonal)
    assert C == 107 and X == 99 and scalar(0,C,0)[0] >= X
    print('Integer relaxation example K, X, diagonal degrees', C, X, diagonal)


coverage()
profile_data = defaultdict(list)
for B,C,p,prices in histograms(TMP):
    profile_data[B].append((C,p,prices))
for B,m in enumerate([104,102,98]):
    assert min(C for C,_,_ in profile_data[B]) == m
example()


@cache
def hist_cap(B, K, c, n):
    if B >= 3:
        return 168
    best = -1
    for C, p, prices in profile_data[B]:
        L, R = p[4], K-C
        if R < 0 or (R and not L) or c > 3*n + L + R:
            continue
        if B == 0 and sum(p[:3]) >= 21:
            continue
        if n <= 1 and R in prices:
            best = max(best, prices[R])
        else:
            return 168
    return best


def support(B, e, u, c, n):
    K = 125-e-2*B-u
    cap, rate = scalar(B,K,n)
    if 607*(e+2*B) + 397*u > 17807 + 200*B:
        return K, rate, cap, -1, '607'
    if B <= 3 and 665*(e+2*B) + 455*u + 58*15 > 20185 + 200*B:
        return K, rate, cap, -1, '665'
    h = hist_cap(B,K,c,n)
    return K, rate, cap, h, 'hist' if h < 0 else 'price'


def project(path, baseline):
    latest = read(path, '4cd90c7e1153acdc5fa9fce08516b30556be0a273d5fd4b0623440faa5db5485' if baseline else None)
    rows = {}
    for v in latest:
        key = integers(v, KEY)
        H,a,E,D,e,j = key
        if e > {25:28,26:32,27:38,28:42,29:48}.get(a,100):
            continue
        assert key not in rows
        rows[key] = integers(v, ('X','Xmax'))
    if baseline:
        assert counts(rows) == (390,6551,39502)
    cuts = read(CLOSURE / 'cuts.csv', 'f0d1b2a1a3dfe5d5ff1bf7edb11887919278ac1810bc69e2c84f6a67e6eea441')
    original = {k:val for k,val in rows.items() if k[0] == 42}
    alternatives = defaultdict(list)
    detailed = []
    for v in cuts:
        H,E,e,D,B,u,c,p,mask,f = integers(v, 'H E e D B u m p mixed_mask X_floor'.split())
        key = (H,25,E,D,e,1)
        if H != 42 or key not in original:
            continue
        lo, hi = original[key]
        assert e >= E >= 16 and e%2 == E%2 == 0
        assert D == e+u+c and p+c == 125-e-2*B-u
        for n in range(mask.bit_length()):
            if not (mask >> n)&1:
                continue
            assert (not n and not c) or (n > 0 and c >= 3*n+2)
            K, rate, cap, h, reason = support(B,e,u,c,n)
            lower, upper = max(lo,f), min(hi,cap,h)
            keep = int(lower <= upper)
            if keep:
                assert e <= 22 and (B >= 2 or e <= 20)
                assert B != 0 or K >= 105
                if B == 2 and e == 22:
                    assert n == 0 and c == 0 and u <= 1
            alternatives[key].append((lower,upper,keep))
            detailed.append((*key,B,u,c,n,K,lo,hi,f,rate,cap,h,lower,upper,keep,reason))
    assert set(alternatives) == set(original)
    retained = {}
    out = []
    for k,(lo,hi) in sorted(rows.items()):
        H,a,E,D,e,j = k
        if H == 42:
            vals = [(l,h) for l,h,ok in alternatives[k] if ok]
            if vals:
                lo,hi = min(l for l,h in vals),max(h for l,h in vals)
            else:
                hi = -1
        elif a == 25 and e > 22:
            hi = -1
        if hi >= lo:
            retained[k] = lo,hi
        if a == 25:
            out.append((*k, *rows[k],lo,hi,int(hi>=lo)))
    print('Input', path.name)
    for H in [None, *range(34,43)]:
        a = [k for k in rows if H is None or k[0] == H]
        b = [k for k in retained if H is None or k[0] == H]
        print(H or 'all', counts(a), '->', counts(b))
    h42 = {k:v for k,v in retained.items() if k[0]==42}
    print('H42 refined supports', len(detailed), '->', sum(v[-2] for v in detailed))
    print('H42 eliminations', Counter(v[-1] for v in detailed if not v[-2]))
    print('H42 e22 supports by B', Counter(v[6] for v in detailed if v[4]==22 and v[-2]))
    print('H42 tighter upper envelopes',sum(h < rows[k][1] for k,(l,h) in h42.items()))
    for E in sorted({k[2] for k in h42}):
        t = [(l,h) for k,(l,h) in h42.items() if k[2]==E]
        print('H42 E, rows, minX, maxX', E,len(t),min(l for l,h in t),max(h for l,h in t))
    assert min(l-k[2] for k,(l,h) in h42.items()) >= 63
    if baseline:
        write('Supports.csv','H a E D e j B u c n K Xmin Xmax cutMin rate scalar hist lower upper keep test',sorted(detailed))
        write('Frontier.csv','H a E D e j Xmin Xmax lower upper keep',out)


project(ROOT / 'integration' / 'Latest.csv.gz', True)
if len(sys.argv)>2:
    project(Path(sys.argv[2]), False)
