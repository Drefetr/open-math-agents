"""Verify the full-excess bound and every even internal excess >=22 at H=32.

Depends on Order67Lower30. Also uses the small finite selection lemmas
from Order67Lower32, whose prior replay is separate. Keep assertions enabled.
"""
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Enable Python assertions")
HERE = Path(__file__).resolve().parent
BASE = HERE/"Order67Lower32"/"Order67Excess16"/"Order67Lower30"
sys.path.insert(0,str(BASE))
import Verify as V
import Order67StrictCut as C

THETA = [0]*10+[6,16,30,44]
Q = (0,0,0,0,2,2,3,5)
CASES = {'full':(0,0), 'debt':(22,26), 'small':(22,26), 'mid':(28,30),
         'large':(32,34), 'first':(36,38), 'last':(40,46), 'tail':(48,102)}


def lost_cap(eight):
    # (l,b) light and other lost neighbours of the current lost light.
    # (t,g,f) edges light-light, light-other and other-other among them.
    cases=set()
    for code in eight.codes(8):
        G=[(code>>(9*i))&255 for i in range(8)]
        count=int.bit_count
        for S in range(256):
            if any(count(G[i])>3 or count(G[i]&S)>1 for i in range(8) if S>>i&1):continue
            l=count(S)
            t=sum(count(G[i]&S) for i in range(8) if S>>i&1)//2
            for H in range(256):
                if H&S:continue
                b=count(H)
                g=sum(count(G[i]&H) for i in range(8) if S>>i&1)
                f=sum(count(G[i]&H) for i in range(8) if H>>i&1)//2
                cases.add((l,b,t,g,f))
    n=0
    for c,z in [(7,14),(9,13),(10,12),(11,11)]:
        for a in range(c+1):
            r=c-a
            bound=4*c+a-z
            if min(c*c//3,a*a//3+a*r+min(r*(r+1)//4,3*r,r*(r-1)//2))<=bound:continue
            assert r>0
            for k in range(a*a//3+1):
                recs=[(l+2*b,t*(3*l-r-3),l*(2*b-a)-g,l*(2*l-r)-2*t)
                      for l,b,t,g,f in cases if l<r and b<=a and k<=f+(a*(a-1)-b*(b-1))//2]
                if not recs:continue
                ok=False
                for A in range(11):
                    for B in range(11):
                        for D in range(7):
                            if all(r*(20*p-A*q-B*u-D*v)<40*(bound+1-k) for p,q,u,v in recs):
                                ok=True
                                break
                        if ok:break
                    if ok:break
                assert ok,(c,a,k)
                n+=1
    print('Lost cap checks',n)


def check_links():
    lost_cap(C.eight)
    # The full induced eight-link satisfies the monotone necessary tests.
    rows = C.eight.codes(8)
    assert len(rows)==7
    counts = [0]*9
    for code in rows:
        G = [{j for j in range(8) if code>>(9*i+j)&1} for i in range(8)]
        for mask in range(256):
            D = {i for i in range(8) if mask>>i&1}
            edges = sum(len(G[i]&D) for i in D)//2
            assert edges or len(D)<=4
            counts[len(D)] = max(counts[len(D)], edges)
    assert counts==[0,0,1,2,4,6,8,10,12]
    print("Induced eight-link caps",counts,flush=True)


@lru_cache(None)
def table():
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td)/'upper'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'UpperFloor.cpp'),'-o',str(exe)],check=True)
        data = subprocess.check_output([str(exe)])
    digest = hashlib.sha256(data).hexdigest()
    print("Upper deletion table",digest,flush=True)
    assert digest=='a4b6a0075018ce5fc28d71e851b4bd71354789b411a879122c695224b00fcbe8'
    rows = [tuple(map(int,line.split(b','))) for line in data.splitlines()[1:]]
    return [r for r in rows if r[1]%2==0]


def high(M,hi,first):
    # 'first' uses the averaged first deletion only when residual e <=20.
    scale = 6 if first else 1
    row = 'first' if first else 'allHigh'
    assert 22<=hi<=46
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            h = d-b
            z = scale*((32-2*t)*(d+b)+2*(13-d)*(h-a))
            if first:
                z += (32-t)*(5-b)*f + t*r
            if b>=6:
                e = hi-(0,8,14,18,22)[min(r+a,4)]
                j = 0 if e<14 else 1 if e<=34 else 2
                penalty = min(scale*(4*V.S.T[12][66-d-i]+16*i)+127*(first and e<22 and i>0)
                              for i in range(j+1))
                z += scale*min(2*(h*h//4),h*k)-penalty
            c[row] = z
        elif v[0]=='mark':
            _,x,y = v
            c[row] = sum(-2*scale*(13+t[0])+first*(t[0]-t[1]-(5-t[0])*t[2])
                         for p,t in ((x,y),(y,x)) if p[0]>=6)


def phi(b,j):
    u,r = divmod(j+Q[j],3)
    return (3-r)*THETA[b+u]+(r*THETA[b+u+1] if r else 0)


def exterior(M):
    M.rhs['legacy'] = M.target
    old,M.cols = M.cols,[]
    for v,s,c in old:
        c['legacy'] = s
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a = v
            j = d-b-a
            assert j>=0
            s = 87*(d+b)-29*j*(not f)
            if b>=6:
                assert j<=7 and not f
                s += 116*Q[j]-phi(b,j)
        elif v[0]=='mark':
            s = 14*int(min(v[1][0],v[2][0])>=6)
        elif v[0]=='cut':
            _,T,e,D,loss = v
            if D>=e+8:
                continue
            assert loss<=678 and 24<=T<=35 and s==3*loss
            s += 232*(T==24)+174*(D>=e+5)
        else:
            assert s==0
        M.add(v,s,c)
    M.start = len(M.cols)  # The surcharge is a step in D.


def system(name):
    lo,hi = CASES[name]
    if not lo:
        M = V.B.System(32,'excess')
        M.target = 104
        return M
    # Reuse the earlier profiles, supply and contact rows. Replace both the
    # deletion table and high-root row. Restore the imports for other replays.
    save = V.CASES,V.AllHigh.apply,V.deletion_table,V.B.losses,V.S.table,V.S.H,V.S.L
    try:
        V.CASES = {**V.CASES,32:[]}
        V.AllHigh.apply = lambda M,hi:M
        V.deletion_table = table
        M = V.system(32,lo,hi,24,35)
    finally:
        V.CASES,V.AllHigh.apply,V.deletion_table,V.B.losses,V.S.table,V.S.H,V.S.L = save
    assert M.target==87*1336
    if hi<=46:
        high(M,hi,name=='first')
    if name=='debt':
        M.rhs['debt8'] = 8
        for v,_,c in M.cols:
            if v[0]=='cut':
                c['debt8'] = v[3]-v[2]
    elif name=='small':
        exterior(M)
    keys = set(M.rhs)
    for v,s,c in M.cols:
        keys.update(c)
    M.keys = sorted(keys,key=lambda k:(k not in M.eq,str(k)))
    return M


def run():
    check_links()
    prices = json.loads((HERE/'UpperPrices.json').read_text())
    assert set(prices)==set(CASES)
    for name in CASES:
        M = system(name)
        print(name,end=' ',flush=True)
        assert M.verify(prices[name])<0
    print("H=32 upper range verified.",flush=True)


if __name__=='__main__':
    run()
