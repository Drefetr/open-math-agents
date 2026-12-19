"""Second audit of the H=34 and 35 transfers. No optimizer or Replay imports."""
import argparse
import csv
import gzip
import json
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit('Enable assertions')
BASE = Path(__file__).resolve().parents[1]
SRC = BASE.parents[1] / 'inactive_recurrence' / 'round5'
sys.path.insert(0, str(SRC))
import Peeling
import System

KEY = 'H a E D e j'.split()
SCALE = 10**8


def bits(mask):
    while mask:
        x = mask.bit_length()-1
        yield x
        mask ^= 1 << x


def prices(name):
    with gzip.open(SRC / (name + '.json.gz'), 'rt') as f:
        return json.load(f)


def source():
    live = {}
    with gzip.open(BASE/'Records.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            key = tuple(int(row[c]) for c in KEY)
            mask = int(row['retained_Xmask'])
            if key[0] in (34,35) and mask:
                assert key not in live
                live[key] = mask
    out = {}
    with (SRC/'Records.csv').open() as f:
        for row in csv.DictReader(f):
            key = tuple(int(row[c]) for c in KEY)
            outmask = int(row['retained_Xmask'])
            assert key not in out and live[key] == int(row['input_Xmask'])
            assert 0 <= outmask and not (outmask & ~live[key])
            assert key[0] != 34 or not outmask
            out[key] = outmask
    assert live.keys() == out.keys() and len(out) == 2920
    return live, out


@cache
def cutmin(r,m):
    n = r+m
    for cut in range(13*n+1):
        if Peeling.floor(n,r,cut) <= 2*(cut + n*n//3):
            return cut
    raise ValueError('No finite cut')


def domains(live,H):
    # Set the X first and group its admissible mixed counts.
    jobs = defaultdict(dict)
    for k,mask in live.items():
        h,a,E,D,e,j = k
        if h != H or (H == 34 and E >= 44):
            continue
        r = 67-H-a
        use = a == 25 or E < 24 or (H == 34 and a == 33 and E == 24)
        if H == 34:
            assert use == (j == 1)
        for x in bits(mask):
            for m in range(H-(x+3)//4+1):
                if D-e >= cutmin(r,m):
                    g = r,m,1 if use else 2
                    jobs[g][k] = jobs[g].get(k,0) | (1 << x)
    return jobs


def initial(H,g,rows):
    r,m,j = g
    return dict(
        D=min(k[3] for k in rows),
        e=min(k[4] for k in rows)+cutmin(r,m),
        ext=min(k[4]+Peeling.floor(r+m,r,k[3]-k[4]) for k in rows),
        x=min((v&-v).bit_length()-1
              for v in rows.values()),
        rank=6 if H==34 and j==1 else 0)


def common(H,g,u,b,pars):
    r,m,j = g
    cols,eq = System.table(m,r,u,b,H)
    rhs = dict(pars,A=67-H-r,I=r,M=m,Y=H-m,upper=-u,B=-2*b,strict=-200000)
    if j == 2:
        for _,col in cols:
            for t in list(col):
                if t == 'phi' or isinstance(t,tuple) and t[0] == 'sh':
                    del col[t]
    names = set(rhs)
    for _,col in cols:
        names.update(col)
    return cols,rhs,sorted(eq,key=str)+sorted(names-eq-{'width'},key=str),len(eq)


def evaluate(matrix,p,goal,sign=1,scale=SCALE,raw=False):
    cols,rhs,names,q = matrix
    assert len(set(names)) == len(names) == len(p)
    assert all(type(v) is int for v in p) and all(v <= 0 for v in p[q:])
    y = dict(zip(names,p))
    y['width'] = 0
    y[goal] -= sign*scale
    residual = min(0,min(sum(y[k]*v for k,v in col.items()) for _,col in cols))
    upper = sum(p[i]*rhs.get(k,0) for i,k in enumerate(names))
    # Restore the goal coefficient in the multiplier map.
    y[goal] += sign*scale
    assert 67+435+35+2*35*13**2 <= 13000
    return (upper-13000*residual)//(1 if raw else scale), y


@cache
def placements(r,m,c):
    # Enumerate the number of edges of each interior kind, deducing the
    # individual degree totals from counts, in place of enumerating profiles.
    n = r+m
    cap = Peeling.dense_cap(n,c)
    lower = Peeling.floor(n,r,c)
    if not 2*(c+cap) >= lower:
        return ()
    out = defaultdict(list)
    for ai in range(c+1):
        am = c-ai
        for im in range(min(r*m,13*r-ai,7*m-am)+1):
            ci,cm = ai+im,am+im
            for mm in range(Peeling.dense_cap(m,cm)+1):
                T = cm+2*mm
                if not (5*m <= T <= 7*m and 10*m-T <= cm):
                    continue
                if Peeling.floor(m,0,cm) > T+cm or Peeling.floor(m,0,T) > 2*T:
                    continue
                for ii in range(min(Peeling.dense_cap(r,ci),cap-mm-im)+1):
                    S = ci+2*ii
                    if not (5*r <= S <= 13*r and S+T+c >= lower):
                        continue
                    if Peeling.floor(r,r,ci) <= S+ci and Peeling.floor(r,r,S) <= 2*S:
                        for h in range(m+1):
                            g=T-5*m-2*h
                            f=m-h-g
                            if min(f,g)>=0:
                                out[S,T].append((f,g,h,ai,am,ii,im,mm))
    return sorted(out.items())


def recover35(live,want,full=None):
    jobs = domains(live,35)
    ps = prices('Next')
    assert len(jobs) == len(ps) == 151
    got = defaultdict(int)
    for group,steps in ps:
        g = tuple(group)
        r,m,j = g
        rows = jobs.pop(g)
        pars = initial(35,g,rows)
        U = 1486
        tests = []
        for target,p in steps:
            assert target in ('width','e','ext','x','D')
            mat = common(35,g,U,140,pars)
            w,y = evaluate(mat,p,target)
            coeff = {k:y[k] for k in ('e','ext','x','D','T','S','u') if y.get(k)}
            assert all(v<0 for v in coeff.values())
            # Multiplying this strict upper bound by SCALE accounts for the
            # remainder discarded in the old integral width or sum bound.
            lim = (w+1)*SCALE-sum(mat[1].get(k,0)*v for k,v in coeff.items())
            coeff[target] = coeff.get(target,0)-SCALE
            tests.append((lim,coeff))
            if target == 'width':
                U = min(U,2*(w//2))
        if U < 0:
            continue
        for k,mask in rows.items():
            H,a,E,D,e,j = k
            for c in range(cutmin(r,m),D-e+1):
                for (S,T),patterns in placements(r,m,c):
                    vals = dict(e=e+c,D=D,u=D-e-c,S=S,T=T,ext=e+c+S+T)
                    low = 18*a-2*D+e+c+max(S,12*r-S)+12*35+T
                    passed = 0
                    for x in bits(mask):
                        vals.update(x=x,width=low+2*x+6*((x+3)//4))
                        if all(lim+sum(vals[i]*v for i,v in co.items()) > 0 for lim,co in tests):
                            passed |= 1 << x
                    if passed:
                        got[(*k,c,m)] |= passed
                        if full is not None:
                            for pattern in patterns:
                                row = (*k,c,D-e-c,m,S,*pattern)
                                assert row not in full
                                full[row] = passed
    assert not jobs
    fine = defaultdict(int)
    for k,v in got.items():
        fine[k[:6]+k[7:]] |= v
    expected = {}
    with (SRC/'Next.csv').open() as f:
        for row in csv.DictReader(f):
            k = tuple(int(row[c]) for c in KEY+['m'])
            assert k not in expected
            expected[k] = int(row['retained_Xmask'])
    assert fine == expected
    coarse = defaultdict(int)
    for k,v in fine.items():
        coarse[k[:6]] |= v
    assert coarse == {k:v for k,v in want.items() if k[0]==35 and v}
    print('A2. H35 cuts by (key,c,m), by (key,m), by key',
          [(len(d),sum(v.bit_count() for v in d.values())) for d in (got,fine,coarse)],flush=True)
    return got


def check34(live):
    import Trim

    def step(mat,t,p,U,B):
        assert t in ('width','B')
        value,_ = evaluate(mat,p,t,1 if t=='width' else -1)
        if t == 'width':
            assert value < U
            return 2*(value//2),B
        assert value < 2*B
        return U,value//2

    jobs = domains(live,34)
    assert len(jobs)==100
    survivors = {}
    for group,steps in prices('Proof'):
        g=tuple(group)
        rows = jobs.pop(g)
        pars = initial(34,g,rows)
        U,B = 1478,135
        for t,p in steps:
            U,B = step(common(34,g,U,B,pars),t,p,U,B)
        if min(U,B)>=0:
            survivors[g] = U,B,pars
    assert not jobs and survivors.keys() == {(0,0,1),(0,1,1)}
    limit = prices('Limit')
    assert len(limit) == 2
    for m,seq in enumerate(limit):
        g=0,m,1
        U,B,pars = survivors[g]
        for p in seq:
            U,B = step(common(34,g,U,B,dict(pars,e=24,D=24)),'width',p,U,B)
        assert U<0
    leaves=defaultdict(int)
    for (h,a,E,d,e,j),v in live.items():
        if h==34 and a==33 and E<=24:
            for c in (0,5,6,7):
                if e+c <= d:
                    leaves[e,c,d] |= v
    assert len(leaves)==210
    fixed = set()
    for k,seq,want in prices('Trial'):
        e,c,d = k
        mask = leaves.pop(tuple(k))
        if e+c>=24:
            assert want==0 and not seq
            continue
        m=int(bool(c))
        U,B,_=survivors[0,m,1]
        xmin,xmax = min(bits(mask)),max(bits(mask))
        U = min(U,1206-2*d+e+8*m+2*xmax)
        base=dict(D=d,e=e+c,u=d-e-c,T=c,strict=760*33+312-1524*(e+c))
        for t,p in seq:
            mat = Trim.configure(m,U,B,dict(base,x=xmin,minusX=-xmax))
            if t == 'x':
                xmin = max(xmin,-evaluate(mat,p,t,-1)[0])
            elif t == 'minusX':
                xmax = min(xmax,evaluate(mat,p,t,-1)[0])
            else:
                U,B = step(mat,t,p,U,B)
        allowed = {x for x in bits(mask) if min(U,B)>=0 and xmin<=x<=xmax}
        assert sum(1<<x for x in allowed)==want
        fixed.update((tuple(k),x) for x in allowed)
    assert not leaves and len(fixed) == 140
    # Partition the independently reconstructed survivors. Use integer
    # widths here instead of Model.bound, and the proved caps above.
    sys.path.insert(0, str(BASE.parents[1] / 'by_high/H34'))
    import CollisionFree
    cells = defaultdict(list)
    for (e,c,d),x in fixed:
        assert (e,c) in ((18,0),(20,0),(22,0),(18,5))
        u = d-e-c
        m = c//5
        assert u>=0
        V = 18*33 - d - u + 21*m
        W = V + 18*(34-m) + 2*x
        W -= (W-e-2*c)%4
        cut = {(18,0):1366,(20,0):1368}.get((e,c))
        key = (e,c,max(W,cut) if cut else 0)
        cells[key].append((d,x,u,W,V))
    assert len(cells)==12
    with gzip.open(CollisionFree.PRICES,'rt') as f:
        proof = json.load(f)
    limits = {k:survivors[0,k[1]//5,1][1] for k in cells}
    assert len(proof)==14
    for k,B,terms in proof:
        key = tuple(k)
        e,c,_ = key
        m = c//5
        assert limits[key]==B and B>=0
        # Reuse the constraint columns, independently evaluate each
        # right side without the H35 affine-price routines.
        group = [(34,33,e,d,e,1,c,u,m,0,m,0,0,0,c,0,0,0,x)
                 for d,x,u,W,V in cells[key]]
        mat = CollisionFree.make_model(group,B)
        cols,rhs,labels,s = mat
        assert not {'inc','inc2'}.intersection(labels)
        assert rhs['upper']==-max(z[3] for z in cells[key])
        assert max(CollisionFree.bound(t)['WC'] for t in group)==max(z[4] for z in cells[key])
        assert len(dict(terms))==len(terms)
        prices34 = [0]*len(labels)
        for i,y in terms:
            assert type(i) is int and 0<=i<len(labels)
            prices34[i] = y
        # Evaluate once with zero variable coordinates, keeping the exact
        # numerator so the residual is paid before rounding at each cell.
        knobs = {'D','e','u','x','T','S'}
        assert knobs.issubset(labels[:s]) and not knobs.intersection(rhs)
        numerator,weights = evaluate(mat,prices34,'B',-1,10**11,raw=True)
        scores = []
        for d,x,u,W,V in cells[key]:
            value = (numerator + d*weights['D'] + (e+c)*weights['e'] +
                     u*weights['u'] + x*weights['x'] + c*weights['T'])
            scores.append(value//(2*10**11))
        limits[key] = max(scores)
        assert limits[key]<B
    assert max(limits.values())<0
    print('A2. H34 domains 100, triples 210, cells 140, groups 12, prices 14, maximum B',max(limits.values()))


def restoration_options(i,p,a):
    # No Pareto pruning of users at the high-excess root.
    if i < 10:
        yield 0,0,0
        return
    t = i-p
    for z in range(1+(17,8,3,0)[i-10]):
        for s,j in product(range(1+(14-i)*t),range(1+(14-i)*p)):
            if z+s+j > a-p:
                continue
            k = max(0,s-t)+max(0,j-p)
            if i==11:
                triples = max(0,s-2*t)+max(0,j-2*p)
                conflicts = z*(z-1)//2-z*z//3+k*max(0,z-3)+triples*max(0,(k-1)//2)
            elif i==12:
                conflicts = (z+k)*(z+k-1)//2
            else:
                conflicts = 0
            yield 2*z+s+j,j,conflicts


def high(live):
    import High
    ps = json.loads((SRC/'High.json').read_text())
    bounds = {}
    for a in (32,33):
        answers = []
        for y in ps[str(a)]:
            B = answers[0]//2000000 if answers else None
            assert len(y)==38 and all(type(v)is int for v in y) and max(y[18:])<=0
            assert all(y[i]>=2*y[21] for i in range(24,38,4))
            for A,M,b,h,p,q in High.types(a):
                z = y[0]+A*y[1]+(A*(h-q)-M*h)*y[2]+(p-A*b)*y[3]
                z += A*(q-8)*y[18]+M*(y[19]-y[20])
                z -= 10**6*(A*p if B is None else max(0,b-9))
                if b>=10:
                    i=b-10
                    z -= b*y[4+i]+p*y[8+i]
                    l,s,t,v = y[22+4*i:26+4*i]
                    z += min((delta-2*(a-p))*l-j*s+delta*t+
                             (0 if B is None else (B-C)*v)
                             for delta,j,C in restoration_options(b,p,a))
                for L in range(q*q//4+1):
                    raw = 2*p*(b-1)+(2*b+h-1)*q
                    raw -= max(2*L,A*(3*h+h%2-(h-q)*(h-1)))
                    raw -= A*System.floor(b,h,0,False)
                    inc = [0]
                    for i in range(4):
                        l,s,t,v = y[22+4*i:26+4*i]
                        coefficient = y[4+i]+A*y[8+i]+p*(l+A*s)-q*t
                        if B is not None:
                            coefficient += (L-A*p)*v
                        for offset,(u,w) in enumerate(((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))):
                            coefficient += y[12+offset]*(int(b==10+u and i==w)-int(b==10+w and i==u))
                        inc.append(coefficient)
                    # Allocate all free bare slots at the cheapest per-slot rate.
                    assert z+raw*y[21]+(b-p)*min(inc)>=0
            answers.append(67*y[0]+a*y[1]+44*y[18]+(33-a)*y[19]-y[20])
        bounds[a] = answers
    assert bounds == {32:[17393327,73502455],33:[23261701,75765530]}
    highkeys = [k for k in live if k[0]==34 and k[2]>=44]
    assert len(highkeys)==72
    for k in highkeys:
        _,a,E,D,e,_ = k
        assert E<=e<=D and D-e <= a-27
        assert min(bits(live[k]))*10**6>bounds[a][1]
    print('A2. H34 high-excess keys',len(highkeys),'priced numerators',bounds)


def light_links():
    # All labelled triangle-free graphs without the shortest-cycle ordering.
    def graphs(G,n):
        i = len(G)
        if i==n:
            yield G
            return
        for s in range(1<<i):
            if s.bit_count()+n-i-1<2:
                continue
            if any(s&row and s>>j&1 for j,row in enumerate(G)):
                continue
            H = [row | ((s>>j&1)<<i) for j,row in enumerate(G)]+[s]
            if all(row.bit_count()+n-i-1>=2 for row in H):
                yield from graphs(H,n)

    count = Counter()
    for n in (5,6,7):
        mask = (1<<n)-1
        for G in graphs([],n):
            required = 0
            edges = [(1<<i)|(1<<j) for i,row in enumerate(G) for j in range(i) if row>>j&1]
            for cut in range(1<<(n-1)):
                missed = [e for e in edges if (e&cut) in (0,e)]
                if not missed:
                    break
                if len(missed)==1:
                    required |= missed[0]
            else:
                for out in range(mask+1):
                    if required & ~out:
                        continue
                    count[n]+=1
                    cost = n+out.bit_count()
                    zero = [i for i,row in enumerate(G) if not out & (row | (1<<i))]
                    assert cost>=9
                    if cost==9:
                        assert n==7 and len(zero)==1
                        i=zero[0]
                        assert G[i]==(mask^out)^(1<<i)
                        assert all(row & out for j,row in enumerate(G) if out>>j&1)
                        for j,row in enumerate(G):
                            if (G[i]>>j)&1:
                                assert row.bit_count()==2 and (row&out).bit_count()==1
                    elif zero:
                        assert (n,out.bit_count(),len(zero))==(7,4,1)
    assert dict(count)=={5:12,6:720,7:114600}
    print('A2. Labelled placements',dict(count))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--export',type=Path)
    ap.add_argument('--full',type=Path)
    args = ap.parse_args()
    live,want = source()
    light_links()
    high(live)
    check34(live)
    full = {} if args.full else None
    recovered = recover35(live,want,full)
    if args.full:
        with args.full.open('w',newline='') as f:
            writer = csv.writer(f,lineterminator='\n')
            writer.writerow(KEY+'c u m S m5 m6 m7 AI AM II IM MM input_Xmask'.split())
            writer.writerows((*k,v) for k,v in sorted(full.items()))
        print('A2. H35 full placement entries',len(full),sum(v.bit_count() for v in full.values()))
    if args.export:
        with args.export.open('w',newline='') as f:
            writer = csv.writer(f,lineterminator='\n')
            writer.writerow(KEY+['c','m','Xmask'])
            writer.writerows((*k,v) for k,v in sorted(recovered.items()))


if __name__=='__main__':
    main()
