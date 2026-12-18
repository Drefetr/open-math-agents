"""Replay the H=33 restrictions in Upper40.md."""
from pathlib import Path
from collections import Counter
import csv
import json
import sys

if not __debug__:
    raise SystemExit('Enable assertions')
HERE = Path(__file__).resolve().parent
from Upper33 import U, V, columns
from Loss38 import lost_cap, selection_cost

# Bound on e for validity of each vector. All share the same starting columns.
CASES = {'e32t24':32, 'e34t24':34, 'e34t27':46,
         'tt42_46':46, 'f42_27':42, 'f42_31':42}

def high(M, hi):
    for v,s,c in M.cols:
        root = 0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v[:8]
            h = d-b
            root = (M.H-2*t)*(d+b)+2*(13-d)*(h-a)
            if b>=6:
                rem = hi-(0,8,14,18,22)[min(r+a,4)]
                j = 0 if rem<14 else 1 if rem<=34 else 2
                floor = min(4*V.S.T[12][66-d-i]+16*i for i in range(j+1))
                root += min(2*(h*h//4),h*k)-floor
        elif v[0]=='mark':
            root = -2*sum(13+q[0] for p,q in (v[1:],v[1:][::-1]) if p[0]>=6)
        c['allHigh'] = root

def clip(M):
    """Two aggregate contact inequalities, using only original labels."""
    for v,_,c in M.cols:
        base = 0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v[:8]
            if f:
                base = -V.B.contacts(13,67,d,b)
        if v[0] in ('bare','mark'):
            for p,q in (v[1:],v[1:][::-1]):
                if p[2]:
                    base += 2*(q[0]-(v[0]=='bare'))
        if v[0]=='unit' and v[1][2]:
            base = 1
        for i in range(2):
            val = base
            if v[0]=='vertex':
                _,d,b,t,k,f,r,a = v[:8]
                if b>=6:
                    cap = 4*(66-d)-V.B.contacts(13,67,d,b)
                    if d==b and b>=11:
                        z = (8,3,0)[b-11]
                        cap = min(cap,2*(34-r+z),2*((14-b)*(b-r)+2*z))
                    val -= 16*r-cap if i and b==d and b>=12 else max(0,16*r-cap)
                if i and f:
                    val += 2*t*(13-b-a)
            if v[0] in ('bare','mark'):
                for p,q in (v[1:],v[1:][::-1]):
                    if p[0]<6:
                        continue
                    if v[0]=='mark':
                        val += 2*(q[0]-q[1])
                    elif q[2] and p[3] and p[0]>=11:
                        val += 2*(q[0]-q[1])
                        if i and p[0]>=12:
                            val -= 2*(5-q[0])
            c['cl',i] = val


def evaluate(M, name):
    """The cut family has one particular member, of multiplicity exactly one."""
    hi = CASES[name]
    high(M,hi)
    keys = set(M.keys)|{'allHigh',('cl',0),('cl',1)}
    P = json.loads((HERE/(name+'.json')).read_text())
    assert set(P)<=set(map(str,keys))
    prices = {k:P.get(str(k),0) for k in keys}
    assert all(type(z)==int and (z>=0 or k in M.eq) for k,z in prices.items())
    S = V.B.SCALE
    fixed = -S*M.target - sum(prices[k]*v for k,v in M.rhs.items())
    rounding = Counter()
    cuts = {}
    for v,s,c in M.cols:
        assert type(s)==int and all(type(z)==int for z in c.values())
        coeff = s*S + sum(prices[k]*z for k,z in c.items())
        if v[0]!='cut':
            rounding[v[0]] = max(rounding[v[0]],coeff)
            continue
        _,t,e,D,L = v
        if t>=2*e or e>hi:
            continue
        assert s==3*L
        if e==38 and t in (28,34):
            coeff -= 3*S*max(0,L-selection_cost(t,D))
        cuts[t,e,D] = coeff
    fixed += sum(V.B.LIMIT[k]*z for k,z in rounding.items())
    return {k:fixed+z for k,z in cuts.items()}


def run():
    U.check_links()
    lost_cap(U.C.eight)
    M = columns(U.table,14,46)
    clip(M)
    best = {}
    for name in CASES:
        tab = evaluate(M,name)
        print(name,len(tab),'cuts',sum(z<0 for z in tab.values()),'excluded',flush=True)
        for k,z in tab.items():
            best[k] = min(best.get(k,(z,name)),(z,name))
    expected = {(t,e,d) for t in range(24,35) for e in range(14,47,2)
                if 2*e>t for d in range(e,5*t+1)}
    assert set(best)==expected
    rows = [['T','e','D','best_price','upper_numerator','outcome']]
    counts = Counter()
    for (t,e,d),(z,name) in sorted(best.items()):
        if z>=0:
            counts[e] += 1
        rows.append([t,e,d,name,z,'excluded' if z<0 else 'open'])
    print('Remaining (T,e,D) profiles by e',sorted(counts.items()))
    path = HERE/'Profiles33.csv'
    if '--write' in sys.argv:
        with path.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(rows)
    with path.open(newline='') as f:
        assert list(csv.reader(f))==[list(map(str,row)) for row in rows]
    assert set(counts)<=set(range(14,33,2))|{40}, counts


if __name__=='__main__':
    run()
