"""Independent pure-root price checks. Call allows(k, X, c, m) before projecting."""
import csv
import gzip
import json
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

BASE = Path(__file__).resolve().parents[1]
SRC = BASE.parents[1]/'active_contacts'/'round5'
FAMILY = json.loads((SRC/'Family.json').read_text())
ONE = json.loads((SRC/'Single.json').read_text())
assert len(FAMILY) == 6 and all(len(t)==9 and t[-1]>=0 and all(type(x) is int for x in t)
                                for t in FAMILY)
T12 = dict(enumerate((91,97,104,112,120,128,136,146,157,167,178,190,201,213,
                     225,237,250,261,275,289,303,319,334,350,365,381),41))
TYPES = [(d,p) for d in range(6,14) for p in range(d+1) if d<10 or p+d<=17]
SCALE = 10000

def floor(n):
    return 18 if n==25 else 16

def drop(s):
    # Complement of the within-class edges of the balanced tripartition.
    return 8*s - s*s + sum(((s+i)//3)**2 for i in range(3))

@cache
def extra(a,E,p):
    omitted = range(p,a-24)
    if all(E<drop(s)+floor(a-s) for s in omitted):
        return 0
    if E<=46 and (p>=5 or p>=4 and (a<=31 or (a,E)==(32,44))):
        # Use as many independent anchors as needed, ignoring any others.
        q = 4 if a<=31 or (a,E)==(32,44) else 5
        for s in omitted:
            t = s-q
            assert 0<=t<=3
            inside = q*t + [0,0,1,2][t]
            if t==3:
                assert 2*q+3 <= inside   # Extra triangle loses q spokes.
            assert E < 8*s - 2*inside + floor(a-s)
        return 0
    if E<=42 or E<=50 and p>0 or p>=2:
        assert all(E-drop(s)<=42 for s in omitted)
        return 1
    assert E<=52 and min(drop(s)+4 for s in range(1,9))>=10
    return 2

def gain(b,p,root=False):
    clipped = max(0,8*p-{10:51,11:37,12:26,13:13}[b]) if root and b>=10 else 0
    return 2*((b-9)*p-clipped)

@cache
def family_min(a,E,r,m,i):
    # Price columns directly by incidence partitions. Use A, P, I, mixed order.
    qa,ga,ua,qz,ap,zp,az,x,g = FAMILY[i]
    z = r+m
    h = 67-a-z
    active = []
    for b in range(6):
        for n in range(min(z,b)+1):
            for t in range(b-n+1):
                for deficit in range(6-b):
                    w = 13+b-deficit
                    for mark in range(min(z-n,w-2*b-8)+1):
                        q = w-2*b-mark
                        active.append(SCALE*2*w*t - qa*q-ga*mark-ua*deficit
                                      -ap*t-az*n-g*gain(b,b-t-n))
    pure = []
    for d,p in TYPES:
        j = extra(a,E,p)
        cost = 2*T12[66-d-j]+[0,9,19][j]
        for t in range(max(0,d-p-z),d-p+1):
            width = 2*d
            value = 2*(width*t+cost+h*max(0,9-d))
            pure.append(SCALE*value+ap*p+zp*(d-p-t)-x*max(0,d-9)-g*gain(d,p,True))
    def exterior(mixed):
        if not (m if mixed else r):
            return 0
        values = []
        for marked in range(5,14):
            for b in range(14-marked):
                if (b>=6)!=mixed:
                    continue
                # z-1 other exterior nonpures, with disjoint marked and bare contacts.
                for internal in range(z):
                    for both in range(internal,min(z,internal+b+1)):
                        q = marked-internal
                        w = marked+2*b
                        for n in range(b+1-(both-internal)):
                            t = b-(both-internal)-n
                            values.append(SCALE*(2*w*t+h*(18-w)) - qz*q-zp*t
                                          +az*n-g*gain(b,n))
        return min(values)
    return a*min(active)+h*min(pure)+r*exterior(False)+m*exterior(True)

def family_score(a,E,e,u,X,c,m,r,i):
    qa,ga,ua,qz,_,_,_,x,g = FAMILY[i]
    h = 67-a-m-r
    bound = h*(1206-e-c-2*u+2*X)
    return (family_min(a,E,r,m,i) + qa*(8*a+e) + c*(ga+qz) + ua*u + x*X
            + g*(12*e-6*a) - SCALE*bound)

@cache
def edge_prices(a,mixed,partial):
    key = 'partial27' if partial else ('mixed26' if a==26 and mixed else str(a))
    S,V,prices = ONE[key]
    assert type(S) is type(V) is int
    den = a-partial
    rows = []
    for (d,p), (l,z,b,g) in zip(TYPES,prices,strict=True):
        assert min(l,z)>=0 and all(type(x) is int for x in (l,z,b,g))
        rows.append((d,p,l,z,b,g))
    for first,second in combinations_with_replacement([t for t in rows if t[0]>t[1]],2):
        def payable(source,target):
            _,p,l,z,b,_ = source
            d,q = target[:2]
            return den*(2*l*d-z*q-b) - 2*l*q*(p==int(partial))
        assert payable(first,second)+payable(second,first)>=0
    residual = {}
    for k in range(6):
        for s in range(6-k):
            width = 18-k-2*s
            debt = max([0]+[g-l*width for d,p,l,z,b,g in rows if p])
            residual[k,s] = debt*(5-k-s)-V*k
    U = max(residual[k,0] for k in range(6))
    L = -min((U-y)//s for (k,s),y in residual.items() if s)
    assert all(U+L*s>=y for (k,s),y in residual.items())
    return S,V,U,L,min(t[2] for t in rows),rows

@cache
def singleton(a,e,u,X,c,bare,partial):
    # Use doubled width first, then clear the averaging denominator.
    h = 67-a-int(c>0)
    den = a-partial
    S,V,U,L,q,rows = edge_prices(a,c>0,partial)
    delta = (13*a-u+9*h+X+c+bare)%2
    wa = 18*a-e-c-2*u
    w = wa + 2*(9*h+X-delta) + 2*bare+c
    assert w%2==0
    correction = 0
    roots = []
    for d,p,l,z,b,g in rows:
        avg = p==int(partial)
        terminal = 2*T12[66-d-int(p<=int(partial))] + 9*(partial and not p)
        base = den*(terminal-w//2) + avg*(wa-36*partial)
        demand = a-p-p*(13-(d-p))
        roots.append(l*base+den*(z*demand+b*(d-p)+g*p+q*h*max(0,9-d)-S*max(0,d-9)))
        if d>p and c:
            v = 2*bare+c
            owed = den*(b+z*(bare+c-1))
            pay = l*(den*v-(v-2)*avg)
            correction = max(correction,bare*(owed-pay))
    return (h*min(roots) + den*(S*X-a*U-(e+c)*V-u*L-q*h*delta) - correction)

@cache
def refine(a,E,e,u,X,c,m,r):
    margin,i = max((family_score(a,E,e,u,X,c,m,r,i),i) for i in range(6))
    if margin>0:
        return 'family'+str(i),margin,SCALE
    if r or m>1:
        return None
    if E<=22 or (a,E)==(26,24):
        assert all(E<drop(s)+floor(a-s) for s in range(1,a-24))
        bare = range(6,14-c) if m else [0]
        margin = min(singleton(a,e,u,X,c,b,False) for b in bare)
        if margin>0:
            return 'mixed' if m else 'single',margin,a
    if (a,E,c)==(27,24,0):
        assert E < drop(2)+floor(25)
        margin = singleton(a,e,u,X,c,0,True)
        if margin>0:
            return 'partial27',margin,26
    return None

def branches(r,gap):
    # SmallCut + Eleven, with 0, 1 or 2 positive exterior vertices.
    for z in range(r,3):
        low,high = [(0,0),(5,11 if r else 7),(9,11)][z]
        for c in range(low,min(gap,high)+1):
            yield c,z-r

def stop(a,E,j):
    return j>1 and (E<=22 or (a,E)==(26,24))

def allows(k,X,c,m):
    """Outer test on a covered baseline refinement. No decision on untested families."""
    H,a,E,D,e,j = k
    if not (34<=H<=41 and 26<=a<=33 and 16<=E<=52 and E<=e<=D):
        return True
    if stop(a,E,j):
        return False
    r = 67-H-a
    if D-e>11 or not 0<=r<=2:
        return True
    if (c,m) not in branches(r,D-e):
        return False
    return refine(a,E,e,D-e-c,X,c,m,r) is None

def verify():
    baseline = {}
    with gzip.open(BASE/'Records.csv.gz','rt') as f:
        for row in csv.DictReader(f):
            x = int(row['retained_Xmask'])
            if x:
                k = tuple(int(row[t]) for t in ('H','a','E','D','e','j'))
                assert k not in baseline
                baseline[k] = x
    for d in range(6,14):
        assert 2*T12[66-d] > 2*T12[65-d]+9 > 2*T12[64-d]+19
        assert 2*(T12[66-d]-T12[65-d])>=18
    published = {}
    with gzip.open(SRC/'WideProof.csv.gz','rt') as f:
        rows = csv.reader(f)
        assert next(rows)== 'H a E D e j X c m u price numerator denominator'.split()
        for row in rows:
            key = tuple(map(int,row[:10]))
            assert key not in published and int(row[11])>0
            published[key] = row[10],int(row[11]),int(row[12])
    changes = {}
    with open(SRC/'Intake.csv') as f:
        rows = csv.reader(f)
        assert next(rows)== 'H a E D e j input_Xmask retained_Xmask reason certificate'.split()
        for row in rows:
            k = tuple(map(int,row[:6]))
            old,new = map(int,row[6:8])
            assert k not in changes and old==baseline[k] and 0<=new<old and not (new & ~old)
            changes[k] = new, row[8], row[9]
    assert len(published)==52900 and len(changes)==6549
    kept = {}
    losses = Counter()
    outcomes = Counter()
    for k,mask in baseline.items():
        H,a,E,D,e,j = k
        r = 67-H-a
        if stop(a,E,j):
            assert all(E<drop(s)+floor(a-s) for s in range(1,a-24))
            expected = 0,'all_singletons','Single.md'
        else:
            live = mask
            if a>=26 and D-e<=11 and 0<=r<=2:
                choices = list(branches(r,D-e))
                assert choices
                for X in range((mask & -mask).bit_length()-1,mask.bit_length()):
                    if not mask>>X & 1:
                        continue
                    passed = sum(allows(k,X,c,m) for c,m in choices)
                    outcomes['tested_bits'] += 1
                    outcomes['live_branches'] += passed
                    outcomes['dead_branches'] += len(choices)-passed
                    outcomes['partial_bits'] += 0<passed<len(choices)
                    if not passed:
                        live -= 1<<X
                        for c,m in choices:
                            u = D-e-c
                            certificate = published.pop((*k,X,c,m,u))
                            assert certificate == refine(a,E,e,u,X,c,m,r), (k,X,c,m,certificate)
            expected = live,'shared_contacts','WideProof.csv.gz'
        if expected[0]!=mask:
            assert changes.pop(k) == expected, (k,expected)
            losses[expected[1]] += (mask^expected[0]).bit_count()
        if expected[0]:
            kept[k] = expected[0]
    assert not changes and not published
    assert losses == {'all_singletons':10112,'shared_contacts':23399}
    assert len(kept)==32382 and sum(x.bit_count() for x in kept.values())==389366
    assert all(x%(1<<80)==0 for x in kept.values()) and sum((x>>80)&1 for x in kept.values())==83
    assert outcomes == dict(tested_bits=230395,live_branches=558165,
                            dead_branches=113425,partial_bits=29918)
    example = (35,30,20,36,26,1)
    assert kept[example]>>91 & 1
    assert refine(30,20,26,1,91,9,0,2) == ('family4',68598,10000)
    assert not allows(example,91,9,0) and allows(example,91,10,0)
    print('A5',dict(outcomes))
    print('A5 independently checked 52900 refinements, 33511 deleted bits, 83 records at X=80.')

if __name__ == '__main__':
    verify()
