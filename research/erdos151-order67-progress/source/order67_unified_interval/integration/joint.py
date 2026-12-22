"""Optional joint certificate. See Proof.md for the additional inputs."""
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json
import subprocess
import tempfile

from model import column, vertices

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


@cache
def table():
    src = ROOT / 'order67_lower33/UpperFloor.cpp'
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'floor'
        subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        raw = subprocess.check_output([exe])
    assert hashlib.sha256(raw).hexdigest()=='a4b6a0075018ce5fc28d71e851b4bd71354789b411a879122c695224b00fcbe8'
    result = {}
    for line in raw.splitlines()[1:]:
        a,e,d,loss = map(int,line.split(b','))
        result[a,e,d] = 29*1336-loss
    return result


@cache
def capacity(a,b,p):
    # Independent reimplementation of the Agent 4 bound.
    y = b-p
    best = 0
    for z in range(1+min(a-p,(17,8,3,0)[b-10])):
        for singles in range(1+min((14-b)*y,a-p-z)):
            room = 2*z
            if b==11:
                used = 2*((z*max(0,z-4)+1)//2)+max(0,z-3)*max(0,singles-y)
                room = min(room,13*z-used)
            if room>=0:
                best=max(best,room+singles)
    return min(195-14*b,best)


@cache
def assignments(p):
    return tuple(tuple(S.count(i) for i in range(5))
                 for S in combinations_with_replacement(range(5),p))


def valid(v,a):
    return not (v.b==13 and v.p>4 or a==24 and v.k and v.p+v.q>10)


def row(v,a):
    b,h,k,p,q,c=v
    vals=column(v,a)
    A=int(k>0)
    # Add back the allowance for internal charges, including exceptional zeros.
    reserve = 4 if c==0 and p+q==13 else c
    raw = vals[12]+2*A*p*reserve
    # A: incidences to P by actual marked degree into A.
    charge = tuple(c*A*int(q==8+i) for i in range(5))
    rank = 40*(h-q) if h>=8 else -{0:0,5:160+8*q,6:128+5*q,7:32}[h]
    if A:
        inactive = 10*(h-q)
    elif b>=6:
        inactive = -{0:0,5:40+2*q,6:32+q,7:8}[h]
    else:
        inactive = (-40,-32,-8,24,72,100,110,120,130)[h-5]-20*q*(h>=10)
    return (*vals,A*(q-8),raw,*charge,rank,inactive)


@cache
def loss(a,b,p,counts):
    s = sum(i*n for i,n in enumerate(counts))
    return 2*max(int(b==12 and p==3),8*p+s-capacity(a,b,p))


@cache
def correction(a,b,p,prices):
    if b<10:
        return 0
    mult,*w=prices
    return max(-mult*loss(a,b,p,S)-sum(n*t for n,t in zip(S,w))
               for S in assignments(p))


@cache
def checked(a):
    """Verify a factored price against every profile and all donor assignments."""
    prices = json.loads((HERE/'joint.json').read_text())[str(a)]
    vs = [(v,row(v,a)) for v in vertices() if valid(v,a)]
    cuts = []
    for r in prices:
        assert len(r)==len(vs[0][1]) and all(type(i) is int for i in r)
        assert min(r[11:29])>=0 and r[30]>=0 and min(r[36:])>=0
        assert sum(bool(z) for z in r[5:7])<=1
        wy=tuple(r[30:36])
        sparse=[(i,t) for i,t in enumerate(r) if t]
        assert all(sum(t*u[i] for i,t in sparse)+correction(a,v.b,v.p,wy)<=0 for v,u in vs)
        cuts.append((*r[:7],r[27],r[28],r[29]))
    return cuts
