"""Both original-33 signs with common support entry, z0, t0 and sum constraints."""
from collections import defaultdict, namedtuple
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import gzip
import io
import subprocess
import sys

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
INT = Path(__file__).resolve().parent.parent
SEL = INT.parent / 'simultaneous_selection'
V1, V3 = INT/'round3/v1', INT/'round3/v3'
TR = SEL/'transition'
sys.path.insert(0, str(TR))
from Promote import PATTERNS, pool


def rows(path):
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt', newline='') as f:
        reader = csv.reader(f)
        Row = namedtuple('Row', next(reader))
        for fields in reader:
            yield Row(*(int(v, 0) if v.startswith('0x') or v.isdigit() else v for v in fields))


def first(x):
    assert x
    return (x & -x).bit_length()-1


def last(x):
    assert x
    return x.bit_length()-1


def bits(mask):
    while mask:
        yield first(mask)
        mask &= mask-1


def interval(a, b):
    return (2 << b) - (1 << max(a, 0)) if b >= max(a, 0) else 0


def losses():
    # Use the original-33 tree-loss parameters, not a later reduced order floor.
    with TemporaryDirectory() as d:
        exe = Path(d)/'tree'
        subprocess.run(['g++', '-std=c++17', '-O3', SEL/'Tree.cpp', '-o', exe], check=True)
        data = subprocess.check_output([exe, '24']).splitlines()
    assert data[0] == b'a,E,D,L,weightOnly'
    L = {}
    for line in data[1:]:
        a, E, D, v, w = map(int, line.split(b','))
        assert v <= w and (a,E,D) not in L
        L[a,E,D] = v
    return L


@cache
def alternatives(a,c,n,H):
    # Match the two upper bounds on the same split of the original deficit.
    options = defaultdict(set)
    for degree_list in PATTERNS[c]:
        if len(degree_list) != n:
            continue
        for (count, r, i, t), v in pool(degree_list).items():
            if r != 67-a-H or count > 34-a:
                continue
            for (_, _, j, _), w in pool((0,)*(34-a-count)).items():
                options[i+j,t].add((v[0]+w[0], v[-1]+w[-1]))
    return options


@cache
def sums(x, y):
    if x.bit_count() > y.bit_count():
        x,y = y,x
    s = 0
    for i in bits(x):
        s |= y << i
    return s


@cache
def paired(x,y,lo,hi):
    # First form the complete sum mask. Then retain each marginal value
    # iff some bit of the other side lands on an accepted sum.
    s = sums(x,y) & interval(lo,hi)
    if not s:
        return 0,0,0
    left = sum(1 << i for i in bits(x) if (y << i) & s)
    right = sum(1 << i for i in bits(y) if (x << i) & s)
    return left,right,s


def inputs():
    for earlier, original in (('SupportInput','Supports'), ('RouteInput','Survivors')):
        assert gzip.decompress((V3/(earlier+'.csv.gz')).read_bytes()) == gzip.decompress(
            (SEL/'round3'/(original+'.csv.gz')).read_bytes())
    origin = {v.id:v for v in rows(TR/'Original5.csv') if v.outcome == 'open'}
    assert len(origin) == 119
    for v in rows(V1/'Origins.csv'):
        u = origin[v.id]
        assert (v.a,v.e0,v.D0,v.X0_min) == (u.a,u.e0,u.D0,u.X0_min)
    signs = iter(rows(V1/'Signs.csv.gz'))
    signed = {}
    for i, p in enumerate(rows(INT/'Transport.csv.gz'),1):
        if p.id not in origin or p.c0 not in map(int,str(origin[p.id].m0).split('|')):
            continue
        v = next(signs)
        assert v[:18] == p
        signed[i] = v
    assert next(signs,None) is None and len(signed) == 135629
    entries = defaultdict(list)
    for s in rows(V3/'SupportInput.csv.gz'):
        entries[s.supportID].append(s)
    assert len(entries) == 862 and sum(map(len,entries.values())) == 97105
    return origin, signed, entries


def rebuild(red, masks, L, origin, signed, entries, *, updating=False):
    old = list(rows(SEL/'Open33.csv'))
    pre = {p[:6]:{int(u):int(m) for u,m in (s.split('/') for s in p.pairs.split('|'))}
           for p in rows(TR/'Pre.csv') if p.j == 1}
    points = defaultdict(dict)
    for q in rows(V1/'Points.csv.gz'):
        H,a,E,D,e,j,u,t,b,m,offset,mask = q
        key = q[:6], D-e-u, m+67-H-a
        assert j == 1 and (t,b) not in points[key]
        if mask:
            points[key][t,b] = mask << offset

    @cache
    def credit(key,c,n,d,t0,t):
        H,a,E,D,e,j = key
        opts = alternatives(a,c,n,H).get((t0,t), ())
        if not opts:
            return 1000
        b = max(min(u,v+4*(d-e-c)) for u,v in opts)
        return -((L[a,E,d]+522*a+534*33+b-29*(1336+2*d-e-c))//44)

    @cache
    def side(key,c,n,d,edits,t0,defects,canonical):
        # The inverse image of each distinct X mask is a set of z0 bits.
        by_z = defaultdict(int)
        for (t,b), mask in points[key,c,n].items():
            if t > t0 or not (defects >> t & 1):
                continue
            if canonical:
                mask &= -1 << credit(key,c,n,d,t0,t)
            if not mask:
                continue
            for z in range(max(0,b-edits-(d-key[3])//2), b-edits+1):
                by_z[z] |= mask
        by_x = defaultdict(int)
        for z, mask in by_z.items():
            by_x[mask] |= 1 << z
        return tuple(by_x.items())

    @cache
    def supports(code,n,r,s,a,tmask,tm1,tm2):
        # Beyond this step no test uses the identities of inactive positions.
        # Keep a genuine least-floor entry per identical defect triple.
        keep = {}
        for row in entries[code]:
            _, orig, left, right, t0, u, v, floor = row
            assert not (left | right) & ~orig and orig < (1 << n)
            assert left.bit_count() == r and right.bit_count() == s
            assert orig.bit_count() <= 34-a and (tmask >> t0) & 1
            assert u and v and not u & ~tm1 and not v & ~tm2
            k = t0,u,v
            if k not in keep or floor < keep[k].XsumFloor:
                keep[k] = row
        return tuple(keep.values())

    seen = set()
    for v in rows(V3/'RouteInput.csv.gz'):
        assert v.transport not in seen
        seen.add(v.transport)
        o = origin[v.id]
        p = signed[v.transport]
        assert (v.a,v.e0,v.D0,o.X0_min) == (o.a,o.e0,o.D0,old[v.id].X_min)
        assert old[v.id][:3] == (v.a,v.e0,v.D0)
        assert p[:14] == (v.id,v.H,v.a,v.E,v.D,v.e,v.c,v.c0,v.n,v.plusAA,
                          v.plusAO,v.signedD,v.reverseH,v.reverseD)
        assert 26 <= v.a <= 31 and 16 <= v.E <= v.e <= v.e0 <= 20
        assert 0 <= v.c <= v.c0 <= 9 and (v.e0-v.e)%2 == 0
        assert old[v.id].slack_mask >> (v.D0-v.e0-v.c0) & 1
        i = (v.e0-v.e)//2
        q = v.c0-v.c
        assert 0 <= v.plusAA <= i and 0 <= v.plusAO <= q
        assert v.signedD == v.D0-2*v.plusAA-v.plusAO >= v.D
        assert v.reverseSignedD == v.D0-2*(i-v.plusAA)-(q-v.plusAO) >= v.reverseD
        assert v.z0mask and not v.z0mask & ~p.z0mask
        assert not v.z0mask & ~interval(p.z0lo,p.z0hi)
        assert p.sumLo <= v.sumLo <= v.sumHi <= p.sumHi
        A = v.H,v.a,v.E,v.D,v.e,1
        B = v.reverseH,v.a,v.E,v.reverseD,v.e,1
        for k,mask,tm,minimum in ((A,v.Xmask,v.prePlus,v.Xlo),(B,v.reverseXmask,v.preMinus,v.reverseXlo)):
            assert 35 <= k[0] <= 41 and k in red and tm == pre[k][k[3]-v.e-v.c]
            lo,hi,near = red[k]
            assert first(mask) == minimum and lo <= minimum <= last(mask) <= hi
            assert not ((mask >> 67) & ((1 << 14)-1)) & ~near
        plus = v.Xmask & masks[A]
        minus = v.reverseXmask & masks[B]
        Z = T = X = Y = S = 0
        options = supports(v.supportID, v.n, 67-v.a-v.H, 67-v.a-v.reverseH, v.a,
                           p.t0mask & old[v.id].defect_mask, v.prePlus, v.preMinus)
        for row in options:
            left = side(A,v.c,v.n,v.signedD,v.plusAA,row.t0,row.plusDefects,True)
            right = side(B,v.c,v.n,v.reverseSignedD,i-v.plusAA,row.t0,row.minusDefects,False)
            for x,z in left:
                for y,w in right:
                    common = z & w & v.z0mask
                    if not common:
                        continue
                    l,r,s = paired(x & plus, y & minus, max(row.XsumFloor,v.sumLo), v.sumHi)
                    if s:
                        Z |= common
                        T |= 1 << row.t0
                        X |= l
                        Y |= r
                        S |= s
        if updating and not S:
            continue
        assert Z and T and S
        yield (v.transport,v.id,v.H,v.a,v.E,v.D,v.e,v.c,v.n,v.reverseH,v.reverseD,
               first(X),last(X),first(Y),last(Y),first(S),last(S),Z,T,X,Y,S)


def main(out):
    origin,signed,entries = inputs()
    red = {v[:6]:v[6:] for v in rows(out/'Reduced.csv.gz')}
    masks = {}
    for v in rows(out/'Records.csv.gz'):
        k, mask = v[:6], v.retained_Xmask
        assert k not in masks and not mask & ~v.input_Xmask
        if mask:
            assert red[k] == (first(mask),last(mask),(mask >> 67) & ((1<<14)-1))
            masks[k] = mask
    by_s = defaultdict(list)
    holes = [0,0,0]
    separate = 0
    with (out/'Paired.csv.gz').open('wb') as raw, gzip.GzipFile(filename='',mode='wb',
              fileobj=raw,mtime=0) as gz, io.TextIOWrapper(gz,encoding='ascii',newline='') as target:
        writer = csv.writer(target,lineterminator='\n')
        data = rebuild(red,masks,losses(),origin,signed,entries)
        for idx,(v,check) in enumerate(zip(data,rows(V3/'Paired3.csv.gz'),strict=True)):
            if not idx:
                writer.writerow(check._fields)
            assert check == v, (check,v)
            writer.writerow((*v[:-5], *map(hex,v[-5:])))
            _,k,H,a,E,D,e,c,n,R,F,l,h,r,t,p,q,*m = v
            for j,x in enumerate(m[-3:]):
                holes[j] += (x.bit_count() < last(x)-first(x)+1)
            separate += p > l+r
            if not idx:
                assert v[:2] == (1,106) and (l,r,p) == (79,79,159)
                assert paired(1<<l,1<<r,p,q) == (0,0,0)
            item = (k,c,(H,a,E,D),(R,a,E,F),origin[k].X0_min,l,r,p-2*E,q-2*E)
            by_s[134-2*a-H-R].append(item)
            by_s['all'].append(item)
    assert holes == [11028,12291,620] and separate == 50664
    print('Gaps in plus, minus, sum', *holes, 'incompatible minima', separate)
    assert set(by_s) == {'all', *range(5)}
    with (out/'Signed.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow('s routes ids zero_routes zero_ids plus_states minus_states X0min plus_min minus_min min_sum_minus_2E max_sum_minus_2E'.split())
        for s in ['all',*range(5)]:
            g = by_s[s]
            zero = [u for u in g if not u[1]]
            row = (s,len(g),len({u[0] for u in g}),len(zero),len({u[0] for u in zero}),
                   len({u[2] for u in g}),len({u[3] for u in g}),
                   *(min(u[i] for u in g) for i in (4,5,6,7)),max(u[8] for u in g))
            writer.writerow(row)
            print('original-33',*row)
    assert (out/'Signed.csv').read_bytes() == (INT/'round4/Signed4.csv').read_bytes()
    assert gzip.decompress((out/'Paired.csv.gz').read_bytes()) == gzip.decompress((V3/'Paired3.csv.gz').read_bytes())


if __name__ == '__main__':
    main(Path(sys.argv[1]))
