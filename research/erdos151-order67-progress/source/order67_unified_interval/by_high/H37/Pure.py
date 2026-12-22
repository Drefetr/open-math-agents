"""Final incidence table for the 37 pure highs. All arithmetic is integral."""
from pathlib import Path
import sys

import Add
import Stars

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'H36'))
from Terminal import tangent

BETAS = (0, 100, 150, 200, 250)
LINK_MAX = (12, 16, 20, 26, 31)


def width(e, D, X):
    V = 540 - 2*D + e
    U = V + 666 + 2*X
    return U - (U-e) % 4, V


def point(e, D, X):
    return dict(e=e, D=D, x=X, u=D-e, ext=e, bAA=e-56)


def entries(f, label):
    return [k[1:] for k in f if isinstance(k, tuple) and k[0] == label]


def private(d, p, option, B, special):
    l, j, C, z, k, demand = option
    missed = p*(27-2*d+p)//2
    extra = max(0, z-(14-d)*p)
    if z+j > missed or C > B-j+(31 if special else 37)*p:
        return False
    if demand > B-j+(13-d)*(12*p-z-extra):
        return False
    return True


def build(special, U, V, B):
    """special means e=D=24. Otherwise allow every unmixed e=24,26."""
    cols, labels, s, rhs = Stars.build(0, 0, 1, B, U, True, (0, 0, V), True)
    eq = set(labels[:s])
    rhs.pop('bAA')
    rows = []
    options = {}
    for f in cols:
        if 'tri' in f:
            (v,), = entries(f, 'supply')
            kind, b, h, R = v
            assert kind == 'A'
            if special and (h == 13 or h+b < 13 or h+R >= 13 or (h+R == 12 and h <= 10)):
                continue
            L = (f['tri']+3*h)//2
            t = b-R
            if special:
                f['limit',b,h,R] = LINK_MAX[h-8]-L
                if h+R >= 11:
                    f['zeros'] = 9-(h+1)//2 if h+R == 11 else 5*h//2
                if h+R == 12:
                    f['local',kind,b,h,R] -= 1
                    f['rare'] = 9-(h+1)//2
            for beta in BETAS:
                f['all',beta] = (1000+2*beta)*(15*37*(2*b+h)+37*f['tri']-6*t*(L-h))
        elif 'Y' in f:
            (d,p), = entries(f, 'diam')
            f['miss',d,p] = p*(27-2*d+p)//2-(30-p)
            n = 66-d
            for beta in BETAS:
                def cost(n,k):
                    return 4*(Add.rounded(n,k)[beta] if d>=10 else tangent(n,k,beta))
                low = cost(n,30-p)
                if not p:
                    low = min(low,cost(n-1,29)+18*(1000+2*beta))
                f['all',beta] = 15*(74000*d-low)
        elif entries(f, 'full'):
            (d,p), = entries(f, 'full')
            if (d,p) not in options:
                options[d,p] = iter(Stars.options(d,p,30))
            option = next(options[d,p])
            l,j,C,z,k,demand = option
            assert (l,j,C,demand) == (f['pin',d,p],-f['priv',d,p],B-f['cnf',d,p],
                                        B-f['zk',d,p]-z*(13-d))
            if not private(d,p,option,B,special):
                continue
            f['zk',d,p] -= (13-d)*max(0,z-(14-d)*p)
            if special and d == 12 and z+k >= 10:
                f['zeros'] = -z
                f['zeroP',d,p] = 0
                if z+k >= 11:
                    f['rare'] = -z
        elif entries(f, 'supply'):
            (v,), = entries(f, 'supply')
            kind,b,h,R = v
            (d,p), = entries(f, 's')
            if special:
                if h == 13 or h+b < 13:
                    continue
                f['slots',d,p,b,h,R] = LINK_MAX[h-8]+f['supply',v]
            if d in (11,12):
                f['zk',d,p] -= R
            for beta in BETAS:
                f['all',beta] = -15*(2000*(2*b+h)+4*beta*(b+h+R))
        elif entries(f, 'link'):
            ends = entries(f, 'link')
            (d,p),(a,q) = ends[0],ends[-1]
            for x,y,z in ((d,p,q),(a,q,p)):
                key = 'miss',x,y
                f[key] = f.get(key,0)+z
            for beta in BETAS:
                f['all',beta] = -15*(4000*(d+a)+4*beta*(p+q))
        rows.append((None,f))
    assert all(next(it,None) is None for it in options.values())
    Add.append(rows,0,U,V,BETAS)
    cols = [f for _,f in rows]
    labels = sorted(eq,key=str)+sorted((set(rhs).union(*cols)|{'bAA'})-eq,key=str)
    return cols,labels,len(eq),rhs
