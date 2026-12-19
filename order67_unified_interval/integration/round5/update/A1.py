"""Independent checks for the original endpoint, PathRank and deletion transfer."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import csv
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Enable Python assertions')

FILE = Path(__file__).resolve()
ROOT = FILE.parents[3]
B = FILE.parents[1]
S = ROOT / 'simultaneous_selection' / 'round5'
V = B.parent / 'round3' / 'v3'
SCALE = 10**8
CAP = dict(vertex=67, bare=435, mark=435, unit=67*13*12, slack=8*67*67,
           repair=67, receive=67*67*39, mix=67*13*13)


def rows(path):
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt', newline='') as f:
        yield from csv.DictReader(f)


def key(row, fields):
    return tuple(int(row[k], 0) for k in fields.split())


def verify_prices(M, book):
    """Check all multipliers together, rounding up each nuisance family."""
    ks = set(M.rhs)
    for _, _, c in M.cols:
        ks.update(c)
    decoder = {str(k): k for k in ks}
    assert len(decoder) == len(ks)
    names = list(book)
    prices = []
    for name in names:
        p = {decoder[k]: v for k, v in book[name].items()}
        assert all(type(x) is int and (x >= 0 or k in M.eq) for k, x in p.items())
        prices.append(p)
    charges = {k: [(i, p[k]) for i, p in enumerate(prices) if k in p and p[k]] for k in ks}
    def evaluate(z, row):
        assert type(z) is int
        scores = [z*SCALE]*len(names)
        for k, x in row.items():
            assert type(x) is int
            if x:
                for i, price in charges[k]:
                    scores[i] += price*x
        return scores
    offsets = evaluate(M.target, M.rhs)
    maxima = {k: [0]*len(names) for k in CAP}
    result = {}
    for kind, z, coeff in M.cols:
        scores = evaluate(z, coeff)
        if kind[0] == 'cut':
            k = kind[1:4]
            assert k not in result
            result[k] = scores
        else:
            best = maxima[kind[0]]
            for i, value in enumerate(scores):
                if value > best[i]:
                    best[i] = value
    for family, counts in maxima.items():
        for i, maximum in enumerate(counts):
            offsets[i] -= CAP[family]*maximum
    return {k: {name: vals[i]-offsets[i] for i, name in enumerate(names)}
            for k, vals in result.items()}


def surplus():
    sys.path.insert(0, str(S))
    import Surplus as U
    from Order24 import T

    @cache
    def one(a, active, doubles, singles, r, j, pure):
        # Explicitly split the single incidences at a retained root between
        # the two colours, separately inside and outside A.
        full = ext = 0
        for n, dr, dj in ((a-active-r-j,0,0), (r,1,0), (j,0,1)):
            if not n:
                continue
            b = doubles-dr
            m = singles-j
            w = 2*b + m + j-dj
            all_scores = []
            exterior_scores = []
            for left in range(j-dj+1):
                for outside in range(m+1):
                    x = b+left+outside
                    y = w-x
                    roots = T[65-x]+T[65-y]
                    all_scores.append(66*w-2*(x*x+y*y+roots))
                    paid = x*(doubles-r+outside)+y*(doubles-r+m-outside)
                    exterior_scores.append((67-a)*w-2*(paid+(1-active)*roots))
            full += n*max(all_scores)
            ext += n*max(exterior_scores)
        bill = 0
        if r and not singles:
            b = doubles
            n = a-r
            bill = (2*(T[66-b]-T[65-b])-18)*n + 16 + 8*r
            if pure and b>=10:
                z = (17,8,3,0)[b-10]
                bill += 2*max(0, 2*n-195+14*b, n-z, 2*n-(14-b)*b-2*z)
        return full-2*bill,ext-2*bill

    @cache
    def local(a,f,b,h,r,j,lam,cycle):
        q = h-j
        if f:
            if cycle and q==5:
                values = [one(a,1,t,8,0,8,False) for t in range(4)]
                return tuple(max(sum(values[x][i] for x in t)
                                 for t in product(range(4), repeat=3) if sum(t)<=7)
                             for i,p in U.PRICES)
            v = one(a,1,b,h,r,j,False)
            return tuple(3*v[i] for i,p in U.PRICES)
        options = []
        for t in range(q+1):
            vals = [one(a,0,b+t,j,r,j,h==0)]
            if cycle and j and q>=2:
                vals.extend(one(a,0,b+t+x,j-1,r+x,j-1,False) for x in (0,1))
            options.append(tuple(map(max,zip(*vals))))
        # With zero threshold exhaust ordered splits. Otherwise each choice
        # can be optimised independently, including both spoke states.
        if not lam:
            return tuple(max(options[u][i]+options[v][i]+options[q-u-v][i]
                             for u in range(q+1) for v in range(q-u+1)) for i,p in U.PRICES)
        copies = q + (2*min(lam,(0,0,0,0,2,2,3,4)[q]) if b>=6 else 0)
        return tuple(p*copies + 3*max(v[i]-p*t for t,v in enumerate(options))
                     for i,p in U.PRICES)

    @cache
    def audit(f,b,h,r,j,lam,cycle,first):
        return tuple(max(local(a,f,b,h,r,j,lam,cycle)[x] -
                         i*(a-28)*(300 if f else -3050) for a in range(first,31))
                     for x,(i,p) in enumerate(U.PRICES))

    prices = json.loads((S/'Surplus.json').read_text())
    actual = list(rows(S/'Surplus.csv'))
    assert len(actual) == 78
    # Reuse column constructors. Verify sign, mass correction and every output
    # independently of Residual.compute, including choice of a narrower domain.
    scores = {}
    for first in (30, 28, 26):
        base = U.standard(U.roots(0, 1378 if first == 30 else 1380, first, 30, 16, 22))
        for cycle, lam in product((0, 1), (0, 2, 3, 4) if first == 26 else (0,)):
            test = ('cycle' if cycle else 'bip') + str(lam)
            name = test + '_' + str(first)
            model = U.model(base, lam, cycle, first)
            assert U.PRICES == ((0,2800),(0,3200),(1,1400),(1,1800))
            for v, _, c in model.cols:
                if v[0]=='vertex':
                    _,d,b,_,_,f,r,j,_ = v
                    assert tuple(c[test] for test in U.PRICES)==audit(f,b,d-b,r,j,lam,cycle,first)
                if v[0]=='cut':
                    a = v[1]
                    assert c['q4']==(23-a if lam else a-24)
                    for i,p in U.PRICES:
                        assert c[i,p]==i*(a-28)*(300*a-3050*(67-a))-2*p*(a-24)*lam
            scores[name] = verify_prices(model, {name: prices[name]})
            del model
        del base
    assert scores.keys() == prices.keys()
    checked = []
    for r in actual:
        a, e, d = k = key(r, 'a e0 D0')
        for branch, lam in product(('bip', 'cycle'), (0, 2, 3, 4)):
            label = branch+str(lam)
            if branch == 'cycle' and d-e < 5:
                assert not r[label]
                continue
            name = label+'_'+str(26 if lam else a-a%2)
            val = scores[name][k][name]
            assert val == int(r[label]) < 0
            checked.append(val)
    print('Surplus numerators, largest', len(checked), max(checked))


def original34():
    sys.path.insert(0, str(S))
    import Original34 as O
    caps = O.bounds()
    M = O.base_model(caps)
    assert M.H == 34 and M.rhs['H'] == 34 and M.rhs['L'] == 33
    prices = json.loads((S/'Original34.json').read_text())
    candidates = {(a, e, d) for a in range(25,34) for e in range(16,caps[a]+1,2)
                  if a < 2*e for d in range(e, 5*a+1)}
    assert len(candidates) == 18761
    outcome = {}
    for stage, ceiling in [('host',72), ('next',52), ('final',46)]:
        live = candidates - outcome.keys()
        assert max(e for a,e,d in live) <= ceiling
        if stage != 'host':
            O.roots(M, ceiling)
            T = O.Upper33.V.S.T[12]
            for v, _, c in M.cols:
                if v[0] != 'vertex' or v[2] < 6:
                    continue
                _, d, b, t, k, _, r, j = v
                h = d-b
                rem = ceiling-(0,8,14,18,22)[min(r+j,4)]
                length = sum(rem >= z for z in (14,35,47))
                bound = min(4*T[66-d-i]+16*i for i in range(length+1))
                term = (34-2*t)*(d+b)+2*(13-d)*(h-j)+min(2*(h*h//4),h*k)-bound
                assert term == c['allHigh']
        names = [stage+'e', stage+'d']
        bucket = verify_prices(M, {n: prices[n] for n in names})
        assert candidates == bucket.keys()
        for k in live:
            for n in names:
                if bucket[k][n] < 0:
                    outcome[k] = n
                    break
    covered = set()
    live = candidates - outcome.keys()
    for r in rows(S/'Original34.csv'):
        h,a,e = key(r, 'H0 a e0')
        assert h == 34
        choices = range(e,5*a+1)
        assert int(r['inputD0'],0) == sum(1<<d for d in choices)
        for name in [*prices, 'retainedD0']:
            assert int(r[name],0) == sum(1<<d for d in choices
                                        if outcome.get((a,e,d),'retainedD0') == name)
        for d in choices:
            assert (a,e,d) not in covered
            covered.add((a,e,d))
    assert covered == candidates and len(live) == 1880
    print('Original 34 price screen',len(candidates),len(live))


def small_link_gain(k):
    # Branch on individual edges. A bipartition is feasible iff the graph is
    # bipartite after identifying the first i vertices (the prescribed ends).
    prices = {2: (70,77,44), 3: (210,170,142,108), 4: (276,254,232,194,144)}
    best = [None]*3
    edges = list(combinations(range(k),2))
    adj = [set() for _ in range(k)]
    def visit(at, count):
        if at < len(edges):
            x,y = edges[at]
            visit(at+1, count)
            if adj[x].isdisjoint(adj[y]):
                adj[x].add(y)
                adj[y].add(x)
                visit(at+1, count+1)
                adj[x].remove(y)
                adj[y].remove(x)
            return
        if not all(adj) or any(len(ns)<2 for ns in adj[2:]):
            return
        for i in (1,2):
            if i == 1 and len(adj[1])<2 or i == 2 and 1 in adj[0]:
                continue
            price = 104*count - 156*(k-i)
            for ns in adj[i:]:
                if len(ns) <= 4:
                    price += max(prices[len(ns)][len(ns.intersection(range(i))):])
            if best[i] is not None and price <= best[i]:
                continue
            colors = {x: 0 for x in range(i)}
            bad = False
            for root in range(k):
                colors.setdefault(root, 0)
                queue = [root]
                while queue:
                    v = queue.pop()
                    for u in adj[v]:
                        if u not in colors:
                            colors[u] = 1-colors[v]
                            queue.append(u)
                        elif colors[u] == colors[v]:
                            bad = True
            if bad:
                best[i] = price
    visit(0,0)
    return best[1:]


def path():
    gains = {k:small_link_gain(k) for k in range(4,8)}
    assert gains == {4:[None,154], 5:[204,376], 6:[559,888], 7:[1284,1382]}
    for k in range(8,13):
        gains[k] = [104*(k*k//4)+120*(k-i) for i in (1,2)]
    upper = []
    for omitted in range(2,12):
        for heavy in range(2 if omitted == 2 else 1):
            margin = []
            for K in product(range(max(4,8-omitted),13),repeat=3):
                if min(K[0],K[2]) < 5:
                    continue
                if omitted == 2 and not heavy and K.count(6)>1:
                    continue
                # Maximise over actual degrees (possibly below induced ones).
                gain = sum(max(gains[d][i] for d in range(5-i,k+1))
                           for k,i in zip(K,(0,1,0)))
                W = max(16, 26-omitted-3)
                # Price deficit at each possible integer excess drop.
                margin.append((1524*(18+24-sum(K)) + gain - 760*W)//1524)
            upper.append(max(margin))
    lower = [14,16,18,24,26,28,28,28,28,26,22]
    assert all(x<y for x,y in zip(upper,lower,strict=True))
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/'seeds'
        subprocess.run([sys.executable,'-B',ROOT/'critical_transfer/round3/Seeds.py',f],check=True)
        data = f.read_text().encode()
    assert hashlib.sha256(data).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    totals = Counter()
    costs = {2:(0,0,8),3:(14,14,11,8),4:(0,0,0,0,8)}
    for raw in data.splitlines():
        d,*v = map(int,raw.split())
        def indices(mask):
            return {x for x in range(d) if mask & (1<<x)}
        G = list(map(indices,v[:d]))
        H = indices(v[d])
        L = set(range(d))-H
        paths = list(map(indices,v[d+4:]))
        assert len(paths) == v[d+3]
        assert all(len(p)==3 and sum(len(G[x]&p) for x in p)==4 for p in paths)
        if any(L-p for p in paths):
            continue
        charge = sum(costs[len(G[x])][len(G[x]&H)] for x in (H if d==8 else L))
        assert charge*(17-2*d) >= 64-102*(d-8)
        totals[d] += 1
    assert totals == {8:39,9:431}
    assert all(-14*d>=64-102*(d-8) for d in range(10,14))
    print('PathRank upper drops',upper,'eligible links',dict(totals))


def minimum(a,extra=False):
    # Even individual excess after the historical floors and PathRank.
    if a == 25:
        return 18
    if a >= 32:
        return 2*(a//4+1)
    if a == 26 and extra:
        return 20
    return next(x for x in (16,18,20) if x>18 or 102*x>=64*a)


def parents():
    fields = 'a e0 D0'
    prior = {int(r['id']): (key(r,fields),int(r['open']))
             for r in rows(S.parent/'round3/Parents.csv') if int(r['open'])}
    proofs = {int(r['id']): key(r,fields) for r in rows(S/'Surplus.csv')}
    assert len(prior)==92 and len(proofs)==78
    path_ids = {i for i, ((a,e,d),_) in prior.items() if e<minimum(a)}
    assert len(path_ids)==70
    for i, (triple,_) in prior.items():
        if i not in path_ids:
            assert proofs[i]==triple
    paid = Counter()
    counts = Counter()
    seen = set()
    for v, p, q in zip(rows(V/'RouteInput.csv.gz'), rows(V/'Paired3.csv.gz'),
                       rows(S/'Pairs5.csv.gz'),strict=True):
        i = int(q['id'])
        t = int(q['transport'])
        assert t not in seen
        seen.add(t)
        assert prior[i][0] == key(q,fields)
        for field in 'transport id H a E D e c n reverseH reverseD'.split():
            assert q[field]==p[field]==v[field]
        for field in 'e0 D0 c0 plusAA plusAO signedD reverseSignedD supportID'.split():
            assert q[field]==v[field]
        assert q['j']=='1'
        for field in 'Xmask reverseXmask sumMask z0mask t0mask'.split():
            name = 'input'+(field if field=='Xmask' else field[0].upper()+field[1:])
            assert int(q[name],0)==int(p[field],0) and not int(q[field],0)
        assert not int(q['pairs']) and not int(q['relationID'])
        expected = ('Order31' if int(q['a'])==31 else
                    'Surplus' if i in proofs else 'PathRank')
        assert q['certificate']==expected+'.md'
        paid[i] += 1
        counts[i in path_ids, int(q['c'])==0] += 1
    assert paid=={i: n for i,(_,n) in prior.items()}
    assert counts=={(True,True):26995,(True,False):8671,
                   (False,True):15746,(False,False):2448}
    print('Original 33 by path-first, remaining surplus',len(path_ids),len(prior)-len(path_ids),counts)


def transfers():
    # Expand the original masks into actual triples before testing.
    origin = set()
    for r,p in zip(rows(S/'Original34.csv'),rows(S/'Parents34.csv'),strict=True):
        h,a,e = key(p,'H0 a e0')
        assert (h,a,e)==key(r,'H0 a e0') and h==34
        initial = int(r['retainedD0'],0)
        final = initial if e>=minimum(a) else 0
        assert key(p,'inputD0 retainedD0')==(initial,final)
        origin.update((a,e,d) for d in range(5*a+1) if final>>d&1)
    assert len(origin)==1588
    assert {k for k in origin if k[1]<minimum(k[0],True)}=={(26,18,d) for d in range(18,46)}
    # Enumerate sequences of actual *orders*, with no repeated support.
    # Absence of a path has the same effect as an infinite floor.
    @cache
    def possible(a,j,extra):
        costs = set()
        for mask in range(1<<(a-25)):
            b = [a]+[t for t in range(a-1,24,-1) if mask>>(t-25)&1]
            if len(b)!=j or extra and 26 in b[:-1]:
                continue
            drop = 0
            for high,low in zip(b,b[1:]):
                s = high-low
                max_edges = max(i*l+(s-i-l)*(i+l) for i in range(s+1) for l in range(s-i+1))
                drop += 8*s-2*max_edges
            costs.add(drop+minimum(b[-1],extra))
        return costs
    keys = 'H a E D e j'
    baseline = {key(r,keys): int(r['retained_Xmask'],0)
                for r in rows(B/'Records.csv.gz') if int(r['retained_Xmask'],0)}
    assert len(baseline)==34689
    reject = {}
    for k,x in baseline.items():
        h,a,E,d,e,j=k
        if h==42:
            continue
        if E<minimum(a):
            reject[k]='PathRank.md'
        elif h==34 and (a,e,d) not in origin:
            reject[k]='Original34.md'
        elif not any(c<=E for c in possible(a,j,False)):
            reject[k]='Concurrent.md/Greedy'
        elif not any(c<=E for c in possible(a,j,True)):
            reject[k]='Concurrent.md/Greedy26'
    for file, n in [('GreedyCuts.csv',9841), ('Greedy26.csv',2709)]:
        src = list(rows(S/file))
        assert len(src)==n
        for r in src:
            k = key(r,keys)
            assert key(r,'input_Xmask retained_Xmask')==(baseline[k],0)
            assert (file=='Greedy26.csv') == r['certificate'].endswith('Greedy26')
            assert reject.pop(k)==r['certificate']
    assert not reject
    print('Original 34 before/after support 26',len(origin),len(origin)-28,'Greedy and Greedy26 verified')


if __name__=='__main__':
    if len(sys.argv)==1:
        parents()
        transfers()
        path()
        for mode in ('surplus','original34'):
            subprocess.run([sys.executable,'-B',FILE,mode], check=True)
    else:
        {'surplus':surplus,'original34':original34}[sys.argv[1]]()
