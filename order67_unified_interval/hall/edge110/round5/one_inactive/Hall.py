"""Independent verification of the mixed Hall bound. All amounts in half-units."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use assertions")

HERE = Path(__file__).resolve().parent
CAP = {8:(17,[21]), 9:(13,[18,26,30]), 10:(8,[24,30,33,35]),
       11:(5,[22,26]), 12:(2,[]), 13:(0,[])}
P = {8:60, 9:120, 10:120, 11:90, 12:-420}


@cache
def floor(d, extra=0, private=0):
    top, limits = CAP[d]
    values = []
    for i in range(top-extra+1):
        cap = limits[i] if i < len(limits) else d*min(5,14-d)
        q = 42+extra-top+i
        values.append(q+max(q,2*q-cap+private))
    return min(values)


def prescriptions():
    # Neighbours in Y of one partner, padding the link with isolates.
    pairs = list(combinations(range(4), 2))
    count = 0
    for codes in product((0,1,2), repeat=len(pairs)):
        edges = [(a,b,t) for (a,b),t in zip(pairs,codes) if t]
        if any(sum(a in tri and b in tri for a,b,_ in edges)==3
               for tri in combinations(range(4),3)):
            continue
        for bits in range(16):
            if any(bits>>a & bits>>b & 1 for a,b,_ in edges):
                continue
            assert any(all(not (bits>>i&1) or s[i]==1 for i in range(4))
                       and all(not (s[a]==s[b]==(3-t if flip else t))
                               for a,b,t in edges)
                       for flip in (0,1) for s in product((1,2),repeat=4))
            count += 1
    return count


@cache
def gain(d, partners, bare):
    # (partner degree, clipped intersection, blocked)
    zeros = sum(h==0 for p,h,w in partners)
    one = any(h==1 and not w for p,h,w in partners)
    best = floor(d, zeros+int(bare and one))
    free = sorted(13-p for p,h,w in partners if h<=1 and not w)
    for i in range(1, min(len(free),13-d)+1):
        best = max(best, floor(d+i)-2*sum(free[:i]))
    if d in (9,10) and any(h==1 or (h==2 and p<=9) for p,h,w in partners):
        best = max(best, floor(d,0,1))
    assert 60 % (13-d) == 0
    return (60//(13-d))*(best-floor(d))


def independent(k):
    """At most one marked spoke. The intersections and blocks are shared."""
    pairs = list(combinations(range(k), 2))
    count = 0
    best = [10**6]*2
    for ds in combinations_with_replacement(P,k):
        base = 120-sum(P[d] for d in ds)
        for hs in product(range(4), repeat=len(pairs)):
            options = [[-1]+[i for i in e if h==1 and ds[i]>=9]
                       for e,h in zip(pairs,hs)]
            for blocks in product(*options):
                # A nine with two blocked unit intersections reuses its bare spoke.
                t = int(any(d==9 and blocks.count(i)==2 for i,d in enumerate(ds)))
                L = max(sum(hs),sum(ds)-25+k+t)
                dirs = [[] for _ in ds]
                for (a,b),h,x in zip(pairs,hs,blocks):
                    dirs[a].append((ds[b],h,x==b))
                    dirs[b].append((ds[a],h,x==a))
                count += 1
                for j in (0,1):
                    value = base+60*L+24*j*max(0,min(ds)-L)
                    value += sum(gain(d,tuple(part),j==0)
                                 for d,part in zip(ds,dirs))
                    assert value >= 150*(k==3)+39*j, (ds,hs,blocks,j,value)
                    best[j] = min(best[j],value)
    print('independent patterns',k,count,'minima',best)
    return best


def bounds():
    assert [floor(d) for d in CAP]==[52,63,75,84,96,113]
    assert all(floor(d,0,1)==floor(d)+1 for d in (9,10))
    for d in P:
        assert (13-d)*(120*d-P[d])+1320*(d-8)==1380+60*floor(d)
        assert 120*d-P[d]>=900
    assert 9+9+10-25==3
    assert 25*1380+42*120==39540 and 39540-1320*30<0
    print('prescribed extensions',prescriptions())
    # Max price by length and exact degree sum, separately for each label.
    maxima = [{0:0}]
    for _ in range(13):
        tab = {}
        for s,p in maxima[-1].items():
            for d in P:
                tab[s+d] = max(tab.get(s+d,-10**6),p+P[d])
        maxima.append(tab)
    bound = {}
    for k in range(14):
        if k in (2,3):
            values = independent(k)
        for j in range(k+1):
            if k in (2,3) and j<2:
                v = values[j]
            else:
                U = 25-k+(j if j>=2 else 0)
                v = 10**6
                for L,p in maxima[j].items():
                    for R,q in maxima[k-j].items():
                        h = max(0,L+R-U)
                        loss = 60*(h+max(0,L+R-2*U))+24*max(0,L-2*h)
                        v = min(v,120-p-q+loss)
            assert v>=150*(k>=3)+39*j,(k,j,v)
            bound[k,j] = v
    return bound


def main(emit):
    bound = bounds()
    assert 39540-1320*28==2580
    assert 150*15+39*9>2580
    sole = min(bound[k,j] for k,j in bound if k>=5)
    assert 150*14+sole>2580
    print('114 edges, budget 2580, many',150*15+39*9,'sole',150*14+sole)
    buf = 'k,marked_A,lower_x2,reserve_x2,signed_vs_old_base_x2\n'
    for (k,j),v in bound.items():
        old = (60,0,0,78)[k] if k<=3 else 270+240*(k-4)
        buf += f'{k},{j},{v},{150*(k>=3)+39*j},{v-2*old}\n'
    path = HERE/'Hall.csv'
    if emit:
        path.write_bytes(buf.encode())
    assert path.read_bytes()==buf.encode()


if __name__=='__main__':
    assert sys.argv[1:] in ([],['--emit'])
    main('--emit' in sys.argv)
