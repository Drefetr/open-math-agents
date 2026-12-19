"""Second 112/113-edge verification. See A4.md for dependencies and scope."""
import csv
import gzip
import hashlib
import subprocess
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Assertions required")
BASE = Path(__file__).resolve().parents[1]
SOURCE = BASE.parents[1]/'critical_transfer'
AGENT = SOURCE/'round5'
sys.path.insert(0, str(AGENT))
import PairColour as PC
from TenPrice import links

pc = int.bit_count


def positions(mask):
    return tuple(i for i in range(9) if mask >> i & 1)


def path_bounds():
    # Combine endpoints first, storing the best charge for each sum of
    # endpoint omissions and each pair of prescribed-edge codegrees.
    def score(f, h, edges):
        return 328*f+30*h-118*max(0, 4*f+h-2*edges)
    results = []
    for k, r, cap in [(2, 1, 3), (2, 0, 6), *((k, k*k//3, 3*k) for k in range(3, 8))]:
        ends = {}
        for d in range(5, 13):
            for x in range(1, d-2):
                if d == 5 and x != 2:
                    continue
                key = min(k, 8-d), x
                value = score(d-1, x, 2*d-5+(d-5)**2//4)
                ends[key] = max(ends.get(key, -1), value)
        total = []
        for ((s, x), u), ((t, y), v) in product(ends.items(), repeat=2):
            for d in range(max(4, x+2, y+2), 13):
                X = 18-8*k+2*r+min(cap, s+t+min(k, 8-d))
                total.append(1524*X+u+v+score(d-2, x+y, d*d//4))
        assert max(total) < 760*(23-k)+312
        results.append(max(total))
    assert results == [15538, 15252, 15204, 10304, 7256, 7256, 7256]


@cache
def weak(g, i):
    # Try all bipartitions up to complementation, with position i deleted.
    for mask in range(1 << (len(g)-1)):
        twice = sum(pc(t & (mask if mask >> j & 1 else ~mask) & ~(1 << i))
                    for j, t in enumerate(g) if j != i)
        if twice <= 2:
            return True
    return False


def peeled(g, h, f, centre, extra=0):
    # Among the neighbours of a light root outside N[centre] start with
    # all lights, then close through nines. A second removed vertex may
    # already be known when testing two light ends together.
    outside = 255 ^ g[centre] ^ (1 << centre)
    lost = outside & ~h
    while True:
        more = sum(1 << i for i in positions(outside & ~lost)
                   if pc(g[i] & (lost | extra)) >= 1+int(f >> i & 1)
                   and (extra or not f >> i & 1))
        if not more:
            return lost
        lost |= more


def candidates(seeds):
    for n, (g, h, force, paths) in enumerate(seeds):
        d = len(g)
        lights = ((1 << d)-1) ^ h
        if any(lights & ~p for p in paths):
            continue
        for f in range(1 << d):
            if force & ~f or f & ~h:
                continue
            if d == 8 and any(pc(peeled(g, h, f, i)) > 5-(f >> i & 1)
                              for i in positions(h)):
                continue
            # With zero omissions, only nines outside a forced path
            # need to request the non-weak reverse flag.
            obligations = []
            for i, N in enumerate(g):
                if f >> i & 1:
                    continue
                rev = 8+(h >> i & 1)
                label = pc(N), pc(N & h), pc(N & f)
                w = weak(g, i)
                ask = rev == 9 and any(not p >> i & 1 for p in paths)
                flags = (False,) if ask else (False, True)
                obligations.append(tuple(((d, rev, w, z, label),
                                           (rev, d, z, w, label)) for z in flags))
            yield (n, f), obligations


def orientations(seeds):
    live = dict(candidates(seeds))
    assert len(live) == 76640
    while True:
        offers = {p for x in live.values() for t in x for p, q in t}
        new = {a:b for a,b in live.items() if all(any(q in offers for p,q in t) for t in b)}
        if len(live) == len(new):
            break
        live = new
    assert len(live) == 73504
    for n, f in live:
        g, h, _, _ = seeds[n]
        if len(g) == 8:
            assert 8-pc(h) <= 3
            assert all(not g[i] & ~h for i in positions(255 ^ h))
    return [(i, f) for i, f in live if pc(f) <= 5]


def test_pair(rows, k):
    # The two cells needing the paired test have only tens above nine.
    patterns = set()
    for g, h, f in rows:
        if pc(f) > k:
            continue
        if len(g) == 9:
            assert 9-pc(h) <= 4
            assert all(pc(g[j]) <= 4 or pc(g[j]) == 5 and pc(g[j] & h) >= 4
                       for j in positions(f))
            continue
        for z in positions(255 ^ h):
            profile = []
            for i in positions(g[z]):
                lost = peeled(g, h, f, i, 1 << z)
                profile.append((f >> i & 1, pc(lost), pc(lost & g[z])))
            patterns.add((8-pc(h), pc(f), tuple(sorted(profile))))
    possible = set()
    for (u, a, L), (v, b, R) in product(patterns, repeat=2):
        if len(L) != len(R) or a+b-sum(t[0] for t in L) > k:
            continue
        if any(all(i == j and x+y-min(c,d) <= 5-i
                   for (i,x,c),(j,y,d) in zip(L,order)) for order in permutations(R)):
            possible.add((u,a,v,b))
    if k == 1:
        assert not possible
        assert all(72-10+j > 4*16 or j <= 2 and 2*(10-j)+4 > 4*j for j in range(11))
    else:
        assert possible == {(1,2,1,0), (1,0,1,2)}
        assert 10*(8-2) > 4*14


def signatures(rows):
    return {(len(g), tuple(sorted((8+(h >> i & 1)+(f >> i & 1),
             100*pc(t)+10*pc(t & h)+pc(t & f)) for i,t in enumerate(g)))) for g,h,f in rows}


def check_prices(rows):
    with (AGENT/'Floor.csv').open() as file:
        reader = csv.reader(file)
        header = next(reader)
        prices = {tuple(map(int,r[:4])):r[4:] for r in reader}
    cells = {(m,a,b,k) for m,a,b in product((112,113),range(14),range(27))
             if (k:=26-a-b) >= 0 and 10*k <= 2*m-8*a-9*b <= 13*k}
    assert prices.keys() == cells and len(cells) == 22
    gaps = []
    for cell, cert in prices.items():
        m, a, b, k = cell
        L = 2*m-8*a-9*b
        if cert[0] in ('Pair','Ten'):
            assert L == 10*k
            if cert[0] == 'Pair':
                assert cell in {(113,9,16,1), (113,10,14,2)}
            else:
                assert cell == (113,13,8,5)
            continue
        gap, u, v, r = map(int, cert[:4])
        fee = dict(zip(map(int,header[8:]), map(int,cert[4:]),strict=True))
        for d, tag in rows[m]:
            p = Counter(i for i,j in tag)
            if p[9]+(d==9)>b or p[10]>k:
                continue
            toll = sum(fee[j] for i,j in tag if i == 17-d)
            assert (u+toll if d == 8 else v-toll) <= r*p[10]
        assert r >= 0 and a*u+b*v-r*L == gap > 0
        gaps.append(gap)
    assert len(gaps) == 19 and min(gaps) == 2


def check_tens(rows):
    # Instead of iterating over possible counts of tens, maximise the
    # charge at fixed heavy subset by allowing as many nines as possible.
    with (AGENT/'Populations.csv').open() as file:
        cert, = (r['cert'] for r in csv.DictReader(file) if
                 [int(r[t]) for t in ('M','n8','n9','n10')] == [113,13,8,5])
    vec = cert.split()
    p,q,z = map(int,vec[:3])
    fee = dict(tuple(map(int,t.split(':'))) for t in vec[6:])
    assert 13*p+8*q+5*z == 10 and int(vec[5]) == 0 and 3000 not in fee
    assert fee[2000] < 0
    offers = {8:set(), 9:set()}
    for d, tag in rows:
        if sum(i==9 for i,t in tag)+(d==9)>8:
            continue
        value = p if d == 8 else q
        for i,t in tag:
            if i == 10:
                offers[d].add(t//10)
                value += fee.get(1000+t//10 if d == 8 else 2000,0)
            elif i != d:
                value += (17-2*d)*fee.get(t,0)
        assert value <= 0
    for g in links():
        if len(g) != 10:
            continue
        for bits in product((0,1),repeat=10):
            count = sum(bits)
            label = [10*len(row)+sum(bits[j] for j in row) for row in g]
            if any(x not in offers[8] for i,x in enumerate(label) if not bits[i]):
                continue
            forced = sum(x not in offers[9] for i,x in enumerate(label) if bits[i])
            if forced > 4:
                continue
            score = z-fee[2000]*min(8,count-forced)
            assert score <= sum(fee.get(1000+x,0) for i,x in enumerate(label) if not bits[i])


def floor(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    lines = path.read_text().splitlines()
    seeds = []
    for line in lines:
        d,*r = map(int,line.split())
        h,_,f,np,*paths = r[d:]
        assert len(paths) == np
        seeds.append((tuple(r[:d]),h,f,paths))
    live = orientations(seeds)
    assert len(live) == 62189 and 113-8*14+3*14//2 < 24
    raw = [(seeds[n][0],seeds[n][1],f) for n,f in live]
    for k in (1,2):
        test_pair(raw,k)
    # Historical mixed-pair lemma and family checker. Use our own list
    # of admissible opposite seeds and only the zero-omission layer.
    seeds2 = [PC.Seed(line) for line in lines]
    PC.LEFT, PC.RIGHT = PC.pools(seeds2,sorted({n for n,f in live}))
    final = [row for row,(i,f) in zip(raw,live,strict=True)
             if PC.required(seeds2[i],f & seeds2[i].touched) == 0]
    prices = {112:signatures(raw),113:signatures(final)}
    assert [len(final), len(prices[112]), len(prices[113])] == [45947,18007,13025]
    check_prices(prices)
    check_tens(prices[113])
    print('A4 independently regenerated orientations, mixed survivors, signatures',
          len(live),len(final),len(prices[112]),len(prices[113]),flush=True)


def clipping():
    # Reuse the independent deficit recursion with the stronger six
    # and seven bounds justified for B=3 at e_C=18.
    src = (BASE.parent/'round4/Recursion110.cpp').read_text()
    pattern = '{0,3,6,9,12,11,8,10,7}'
    assert src.count(pattern) == 1
    with TemporaryDirectory() as temp:
        cpp = Path(temp)/'audit.cpp'
        exe = Path(temp)/'audit'
        cpp.write_text(src.replace(pattern, '{0,3,6,9,12,11,7,7,7}'))
        subprocess.run(['g++','-O3','-std=c++17',cpp,'-o',exe],check=True)
        assert subprocess.check_output([exe,'2','99']) == b''
        got = subprocess.check_output([exe,'3','97'],text=True).splitlines()
        assert got == [f'H 97 0 {i} {29-2*i} {13+i} 0' for i in range(7,14)]


def overlap():
    # Work in units of 1/60 throughout. The comparison uses the same
    # private-group caps as A3, but a different set of permitted moves.
    from A3 import floor as f
    assert [f(d) for d in range(8,14)] == [52,63,75,84,96,113]
    price = {(d,b):60*p-(60//(13-d))*38*b
             for d,p in enumerate((30,60,60,45,-200),8) for b in range(d-7)}
    for (d,b), p in price.items():
        assert 3600*d-p >= 450*60 and 1800*d-p >= 210*60 and p <= 60*60
        for u in range(14-d):
            total = (13-d-u)*(3600*d-p)+60*(660*(d-8)-38*b+450*u)
            assert total <= 60*(690+30*f(d))

    @cache
    def earned(d, moves):
        options = [0, f(d,sum(h==0 for p,b,h,block in moves))-f(d)]
        possible = [13-p for p,b,h,block in moves if h<=1 and not block]
        for n in range(1, min(13-d,len(possible))+1):
            options.append(f(d+n)-f(d)-2*sum(sorted(possible)[:n]))
        if d in (9,10) and any(h==1 or (h==2 and b<=1) for p,b,h,block in moves):
            options.append(f(d,0,1)-f(d))
        return (1800//(13-d))*max(options)

    for k, target in [(2,0),(3,78)]:
        pairs = list(combinations(range(k),2))
        low = 10**7
        for types in combinations_with_replacement(price,k):
            D = sum(d for d,b in types)
            cost = 3600-sum(price[t] for t in types)
            for m in range(2,k+1):
                union = 25-k+m
                eta = max(0,D-union)
                # Try all actual repeated-hit totals. Each unit can
                # remove at most two marked singleton hits.
                M = sum(d for d,b in types[:m])
                for repeats in range(eta, D+1):
                    loss = 30*(repeats+max(0,D-2*union))+12*max(0,M-2*repeats)
                    low = min(low,cost+60*loss)
            for hs in product(range(7),repeat=len(pairs)):
                if sum(hs)>=7 or D-sum(hs)>25-k:
                    continue
                for t in range(1 if k==2 else 1+min(hs)):
                    if D-sum(hs)+t>25-k:
                        continue
                    # The two directions cannot both block a unit.
                    opts = [(-1,i,j) if h==1 else (-1,) for (i,j),h in zip(pairs,hs)]
                    for blocked in product(*opts):
                        if any((int(i in blocked) if t else blocked.count(i))>b
                               for i,(d,b) in enumerate(types)):
                            continue
                        moves = [[] for _ in types]
                        for (i,j),h,x in zip(pairs,hs,blocked):
                            moves[i].append((*types[j],h,x==j))
                            moves[j].append((*types[i],h,x==i))
                        net = cost+1800*sum(hs)+sum(earned(d,tuple(moves[i]))
                                                     for i,(d,b) in enumerate(types))
                        low = min(low,net)
        assert low == target*60
    assert 7*30+60-3*60 > 78 and 4*210-690 >= 78
    special = 450*8-(90*17+30*8)+60
    assert special == 1890
    for B in range(3,63):
        e = 20 if B==3 else 18
        assert 19770+76*B-660*(e+2*B) < special+14*78*(B<=4)


def transfer():
    labels = 'H a E D e j'.split()
    def key(r):
        return tuple(int(r[t]) for t in labels)
    with gzip.open(BASE/'Records.csv.gz','rt') as f:
        old = {key(r):int(r['retained_Xmask']) for r in csv.DictReader(f) if r['a']=='26'}
    assert len(old) == 6480 and min(old.values()) > 0
    kept = {r:x for r,x in old.items() if r[2]>=20 and r[5]==1}
    with (AGENT/'Records.csv').open() as f:
        check = list(csv.DictReader(f))
    assert len(check) == len(old) and {key(r) for r in check} == old.keys()
    for row in check:
        k = key(row)
        x = old[k]
        assert int(row['keep']) == int(k in kept)
        assert (int(row['Xmin']),int(row['Xmax']),int(row['near'])) == (
            (x & -x).bit_length()-1,x.bit_length()-1,(x>>67)&16383)
    assert len(kept) == 2734 and len({r[:4] for r in kept}) == 782
    assert sum(r[2]<20 for r in old)==2357 and sum(r[5]!=1 for r in old)==1389
    print('A4 retained states, groups, records and pairs',
          len({r[:4] for r in kept}),len({r[:3] for r in kept}),
          len(kept),sum(map(pc,kept.values())))
    lost = defaultdict(Counter)
    retained = set()
    with gzip.open(BASE.parent/'round3/v3/Paired3.csv.gz','rt') as f:
        for r in csv.DictReader(f):
            i = int(r['id'])
            if r['a']!='26':
                retained.add(i)
                continue
            for p in ('','reverse'):
                k = (int(r[p+'H']),26,int(r['E']),int(r[p+'D']),int(r['e']),1)
                assert k in old and k not in kept and k[2] in (16,18)
            lost[i][k[2]] += 1
    assert len(lost)==12 and len(retained)==80 and not retained & lost.keys()
    assert sum(sum(v.values()) for v in lost.values()) == 3140
    with (AGENT/'Origins26.csv').open() as f:
        assert {tuple(map(int,row[:4])) for row in list(csv.reader(f))[1:]} == {
            (i,c[16],c[18],c[16]+c[18]) for i,c in lost.items()}


def main():
    transfer()
    clipping()
    overlap()
    path_bounds()
    with TemporaryDirectory() as temp:
        if len(sys.argv) > 1:
            source = Path(sys.argv[1])
        else:
            source = Path(temp)/'seeds'
            subprocess.run([sys.executable,'-B',SOURCE/'round3/Seeds.py',source],check=True)
        floor(source)


if __name__ == '__main__':
    main()
