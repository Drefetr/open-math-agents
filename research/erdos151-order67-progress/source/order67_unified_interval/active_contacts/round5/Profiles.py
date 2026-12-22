"""Before the new prices, enumerate one documented relaxation at equality."""
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'integration'))
from deletion import terminal


def greedy(a,E,D,j):
    # integration/Advance.py, with the actual greedy length of the record.
    w, q = terminal(j,True)
    for i in range(j):
        n = a if not i else 25+j-1-i
        excess = E if not i else 16+8*(j-1-i)
        k = max(8,18-(2*D+10*i-excess)//n)
        w += 2*k
        q += 51*k+56
    return w,q


@lru_cache(None)
def hist(h):
    for_check = []
    for n13 in range(77//4+1):
        for n12 in range((77-4*n13)//3+1):
            for n11 in range((77-4*n13-3*n12)//2+1):
                n10 = 77-4*n13-3*n12-2*n11
                if n10+n11+n12+n13 <= h:
                    for_check.append((n10,n11,n12,n13))
    return for_check


@lru_cache(None)
def charges(ns):
    # The gain at any small pure or mixed vertex is nonpositive.
    def gift(i,p):
        return 2*(i+1)*p-2*max(0,8*p-(51,37,26,13)[i])
    return [sum(n*max(gift(i,p)-rate*p for p in range(8-i)) for i,n in enumerate(ns))
            for rate in range(9)]


def enumerate77(k, branches):
    H,a,E,D,e,j = k
    assert H+a == 67 and D-e <= 7
    w0, q0 = greedy(a,E,D,j)
    for c,m in branches(*k[:5]):
        u,h = D-e-c,H-m
        assert m == int(c>0)
        for b in (range(6,14-c) if m else [0]):
            # Small pure shortfall s=sum(9-d)+. Parity counts all ambient degrees.
            s0 = (13*a-u+9*h+77+b+c)%2
            w = 1206-D-u+154+2*b+c-18*m
            loss = {(5,6):105,(5,7):50,(6,6):52}.get((c,b),0)
            base = 522*67-29*(D+u)+44*77+{0:0,5:76,6:52,7:26}[c]-loss
            for ns in hist(h):
                P = sum(ns)
                q = base+8*P+4*(P-ns[0])
                limit = min(3*(h-P),(w-w0)//2,(q-q0)//58)
                if limit < s0:
                    continue
                # Shared active bare slots after aa internal bare edges.
                aa = min([(5*a-D)//2]+[
                    (rate*(5*a-D)+value+6*a-12*e)//(16+2*rate)
                    for rate,value in enumerate(charges(ns))])
                if aa < 0:
                    continue
                for s in range(s0,limit+1,2):
                    yield (*k,c,u,b,h-P,*ns,s,aa,5*a-D,5*a-D-2*aa,
                           w-2*s-w0,q-58*s-q0)


def generate(keys, branches, table, read, KEY):
    reps = {}
    fields = KEY+' X P B C N c u aa rich W Q'
    for row in read('round3/v3/Joint3.csv.gz',fields):
        if row[6] == 77:
            reps[row[:6]] = row[7:]
    assert reps.keys() == set(keys)
    census, pure = Counter(),set()
    def rows():
        for k in keys:
            P,B,C,N,c,u,aa,rich,W,Q = reps[k]
            w0,q0 = greedy(k[1],k[2],k[3],k[5])
            assert 0 <= rich <= 5*k[1]-k[3]-2*aa
            seen = False
            block = {}
            for row in enumerate77(k,branches):
                if (row[6:8]==(c,u) and row[10:14]==(P-B,B-C,C-N,N)
                    and row[-2:]==(W-w0,Q-q0)):
                    seen = True
                pure.add(row[9:14])
                census[row[-2:]] += 1
                prefix = row[:14]
                if prefix not in block:
                    block[prefix] = [row[14],row[14],*row[15:]]
                else:
                    v = block[prefix]
                    assert row[14] == v[1]+2 and row[15:18] == tuple(v[2:5])
                    assert (v[5]-row[-2],v[6]-row[-1]) == (2*(row[14]-v[0]),58*(row[14]-v[0]))
                    v[1] = row[14]
            assert seen,k
            for prefix, v in block.items():
                yield (*prefix,*v)
    table('Profiles77.csv.gz',KEY+' c u mixed_bare n6to9 n10 n11 n12 n13 shortfall_min shortfall_max aa_max'
          ' slots_max slots_min W_slack Q_slack',rows())
    print('X=77 total',sum(census.values()),'projected populations',len(pure),'width and score gaps',
          min(w for w,q in census),min(q for w,q in census))
    print('Tight W, tight Q, both, within 2 of W, within 58 of Q',
          sum(n for (w,q),n in census.items() if not w),
          sum(n for (w,q),n in census.items() if not q),census[0,0],
          sum(n for (w,q),n in census.items() if w<=2),
          sum(n for (w,q),n in census.items() if q<=58))
