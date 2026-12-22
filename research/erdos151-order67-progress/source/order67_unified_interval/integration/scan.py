"""Exact projection and sparse profile checker. Python 3.10+, no solver."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
from deletion import ceil, paths
import joint
import selection
from original import fixed33
import csv
from model import Vertex, column, vertices, summarize, triples

HERE = Path(__file__).resolve().parent
ROWS = tuple(vertices())
assert len(ROWS)==len(set(ROWS))==4666 and len(set(triples()))==108


@cache
def verify(a):
    """Every accepted row yields an integer inequality <= 0 on the population."""
    cols = [column(v,a) for v in ROWS]
    prices = json.loads((HERE/'prices.json').read_text())[str(a)]
    for y in prices:
        assert len(y)==len(cols[0]) and all(type(z) is int for z in y)
        assert min(y[11:])>=0
        sparse = [(i,t) for i,t in enumerate(y) if t]
        assert all(sum(t*v[i] for i,t in sparse)<=0 for v in cols)
        assert sum(bool(z) for z in y[5:7])<=1
    return [tuple(y[:7]+y[-2:]) for y in prices]


def ceiling(y,H,a,E=None):
    c,h,t,e,d,x,s,w,z = y
    assert x==s==w==z==0
    val = -67*c-H*h-a*t
    if E is None:
        assert d==0 and e>0
        return val//e
    assert d>0
    return (val-E*e)//d


def initial(a,opt):
    if opt.boundary and a==24:
        return 20 if opt.joint else 18
    return 2*(a//4+1) if opt.dense else 8


def interval(lines,W,Q,H):
    lo,hi,slo,shi = 0,4*H,0,H
    for base,x,s,w,q in lines:
        bound = -base-w*W-q*Q
        if x<0:
            lo = max(lo,ceil(-bound,-x))
        elif x>0:
            hi = min(hi,bound//x)
        elif s<0:
            slo = max(slo,ceil(-bound,-s))
        elif s>0:
            shi = min(shi,bound//s)
        elif bound<0:
            return
    lo,hi = max(lo,slo),min(hi,4*shi)
    if lo<=hi and slo<=shi:
        return lo,hi,max(slo,ceil(lo,4)),min(shi,hi)


def orders(a,E,opt):
    out=[]
    for q in range(opt.core,a+1):
        c=a-q
        # Apply the cut to R and then restrict to Q. No R=Q assumption.
        if initial(q,opt)+max(0,8*c-2*(c*c//3))<=E:
            out.append(q)
    return out


@cache
def prior33(a,e,D):
    # The active union survives. Reduction can decrease e and D and increase H,X.
    return min((x for (a0,e0,d0),x in fixed33().items()
                if a0==a and e0>=e and d0>=D),default=133)


def combinedQ(a,E,e,D):
    q=joint.table()[a,e,D]
    if E<=40:
        # A terminating vertex exists by Collapse. Use its R degree.
        q=max(q,29*1336-min(1056,766+58*(D-E)))
    return q


def projection(H, a, opt):
    additional=selection.contacts()[H,a] if opt.contacts else None
    cuts = verify(a)
    extra = joint.checked(a) if opt.joint else []
    emax = min(5*a,ceiling(cuts[0],H,a))
    if opt.boundary and a==24:
        emax = min(24,emax)
    for E in range(initial(a,opt),emax+1,2):
        for D in range(E,min(5*a,ceiling(cuts[1],H,a,E))+1):
            lines = [(67*c+H*h+a*t+E*e+D*d,x,s,w,q) for c,h,t,e,d,x,s,w,q in cuts]
            allowed=paths(a,E,D,opt.core,opt.dense,opt.overlap)
            # Distinguish induced marked excess e from E. In the base projection
            # a null e denotes the entire fibre E,E+2,...,2 floor(D/2).
            top=min(D,24 if opt.boundary and a==24 else D)
            if opt.joint and H==33:
                top=min(top,28)
            q0,xmin,pmin,bmin=selection.read()[H,a,E,D] if opt.selection else (0,0,0,0)
            fmax,cmin=H,0
            if additional:
                if E>additional['E_max'] or D>additional['D_max'] or D-E>additional['Dextra_max']:
                    continue
                top=min(top,additional['e_max'])
                xmin=max(xmin,additional['X_min'])
                pmin=max(pmin,additional['P_min'])
                bmin=max(bmin,additional['P11_min'])
                cmin,fmax=additional['P12_min'],additional['P13_max']
            if xmin>4*H or max(pmin,bmin)>H:
                continue
            for e in (range(E,top+1,2) if opt.joint else [None]):
                x0=0
                if H==33 and opt.joint:
                    x0=fixed33().get((a,e,D))
                    if x0 is None:
                        continue
                if opt.from33:
                    x0=max(x0,prior33(a,e,D))
                    if x0>132:
                        continue
                rows=lines
                baseQ=0
                if opt.joint:
                    assert D<=89
                    baseQ=max(q0,combinedQ(a,E,e,D))
                    add=[(67*c+H*h+a*t+E*f+D*d+e*l,x,s,w,q)
                         for c,h,t,f,d,x,s,w,q,l in extra]
                    if not interval(add,0,baseQ,H):
                        continue
                    rows=add+lines
                for j,(W,Q) in allowed.items():
                    if additional:
                        W=max(W,additional['W_min'])
                        if W>additional['W_max']:
                            continue
                    Q=max(Q,baseQ)
                    box=interval(rows,W,Q,H)
                    if box:
                        lo,hi,pl,ph=box
                        pl=max(pl,pmin,bmin)
                        hi=min(hi,3*ph+fmax)
                        lo=max(lo,x0,xmin,pl+bmin+cmin)
                        pl=max(pl,ceil(lo,4))
                        ph=min(ph,hi-bmin-cmin)
                        b11=max(bmin,ceil(lo-ph,3),ceil(lo-ph-fmax,2))
                        if lo<=hi and pl<=ph and b11<=ph:
                            yield (H,a,67-H-a,E,D,j,W,Q,lo,hi,pl,ph,e,b11)


def catalogue(opt):
    # Group by H,a,E,D. Keep each deletion possibility, with inclusive bounds.
    if opt.envelope:
        f=Path(opt.envelope).open('w',newline='')
        env=csv.writer(f,lineterminator='\n')
        env.writerow('H a r E T D_low D_high X_low X_high P_low P_high eleven_low deletions core_orders records'.split())
    if opt.output:
        stream = Path(opt.output).open('w')
    print('H  states  paths  Emax  Dmax  Xmin  Xmax  Pmin Bmin extremal(a,r,E,D,j,Wmin,Qmin,Xlo,Xhi,Plo,Phi,e,Blo)')
    for H in range(33,44):
        count = indices = 0
        best = None
        emax = dmax = xmax = 0
        pmin = bmin = 68
        for a in range(opt.core,68-H):
            group={}
            prev = None
            for row in projection(H,a,opt):
                _,_,r,E,D,j,W,Q,lo,hi,pl,ph,e,b11 = row
                bmin=min(bmin,b11)
                if opt.envelope:
                    z=group.setdefault(E,[D,D,lo,hi,pl,ph,b11,set(),0])
                    z[:6]=[min(z[0],D),max(z[1],D),min(z[2],lo),max(z[3],hi),min(z[4],pl),max(z[5],ph)]
                    z[6]=min(z[6],b11)
                    z[7].add(j)
                    z[8]+=1
                count += 1
                indices += (prev!=(E,D))
                prev = E,D
                if best is None or (lo,row)<(best[8],best):
                    best=row
                emax,dmax,xmax,pmin = max(emax,E),max(dmax,D),max(xmax,hi),min(pmin,pl)
                if opt.output:
                    cert=selection.contacts()[H,a] if opt.contacts else {}
                    record = dict(H=H,a=a,r=r,E=E,D=D,T=a+E,j=j,Wmin=W,Qmin=Q,
                                  X=[lo,hi],P=[pl,ph],core_min=opt.core,
                                  scope='reduced',e=e,critical_orders=orders(a,E,opt),
                                  branch='noncolourable',from33=opt.from33,
                                  switches=[k for k in ('dense','overlap','boundary','joint','selection','contacts')
                                            if getattr(opt,k)],
                                  pure=dict(degrees=list(range(6,14)),total_max=H,
                                            pop10=[pl,ph],pop11_min=b11,excess=[lo,hi],
                                            pop12_min=cert.get('P12_min',0),pop13_max=cert.get('P13_max',H)),
                                  pending=['profile counts','joint incidences','critical witnesses',
                                           'edge realisation','safe sets'])
                    print(json.dumps(record,separators=(',',':')),file=stream)
            if opt.envelope:
                for E,z in group.items():
                    env.writerow([H,a,67-a-H,E,a+E,*z[:7],'/'.join(map(str,sorted(z[7]))),
                                  '/'.join(map(str,orders(a,E,opt))),z[8]])
        if best:
            print(H,indices,count,emax,dmax,best[8],xmax,pmin,bmin,best[1:],flush=True)
        else:
            print(H,'no projected states')
    if opt.output:
        stream.close()
    if opt.envelope:
        f.close()


def check(record,opt):
    assert record['scope']=='reduced' and record['branch']=='noncolourable'
    pop = Counter()
    for row in record['counts']:
        assert len(row)==7 and all(type(n) is int for n in row) and row[-1]>0
        pop[Vertex(*row[:6])] += row[-1]
    assert sum(pop.values())==67 and pop.keys()<=set(ROWS)
    stats = summarize(pop)
    H,a,E,D,W,X = (stats[k] for k in ('H','a','E','D','W','X'))
    assert 33<=H<=43 and opt.core<=a<=67-H
    assert initial(a,opt)<=E<=D<=5*a
    assert all(stats[i]%2==0 for i in ('E','bare','marked','bareAA','markedAA'))
    # Every crossing component in the triangle conflict graph is nonbipartite.
    assert stats['markedCut'] not in range(1,5)
    if opt.boundary and a==24:
        assert all(v.p+v.q<=10 for v in pop if v.k)
        assert stats['bareAA']+stats['markedAA']<=216
    s = sum(n for v,n in pop.items() if v.b>=10)
    sums = [sum(col) for col in zip(*[[n*t for t in column(v,a,s)] for v,n in pop.items()])]
    assert sums[:7]==[67,H,a,E,D,X,s] and sums[7:11]==[0]*4
    assert min(sums[11:])>=0 and sums[-2]==W
    for v in pop:
        assert v.p+v.q<=a-(v.k>0) and v.c<=s-(v.b>=10)
        assert v.b+v.h-v.p-v.q-v.c<=67-a-s-(not v.k and v.b<10)
    # The pure-private inequality also applies to thirteens alone (Agent 3).
    # In this format c covers all P. Use its generalisation to all four degrees.
    lhs = sum(2*n*(a-v.p-{13:0,12:3,11:9,10:19}[v.b])
              for v,n in pop.items() if v.b>=10)
    assert lhs<=sum(n*v.c*(v.p+min(4,v.p)) for v,n in pop.items())
    allowed = [j for j,(w,q) in paths(a,E,D,opt.core,opt.dense,opt.overlap).items()
               if w<=W and q<=sums[-1]]
    if opt.joint:
        assert all(joint.valid(v,a) for v in pop)
        e=stats['markedAA']-8*a
        assert E<=58 and D<=89 and sums[-1]>=combinedQ(a,E,e,D)
        if opt.selection:
            q0,x0,p0,b0=selection.read()[H,a,E,D]
            assert sums[-1]>=q0 and X>=x0 and s>=p0
            assert sum(n for v,n in pop.items() if v.b>=11)>=b0
        if opt.contacts:
            ad=selection.contacts()[H,a]
            assert E<=ad['E_max'] and e<=ad['e_max'] and D<=ad['D_max'] and D-E<=ad['Dextra_max']
            assert ad['W_min']<=W<=ad['W_max'] and X>=ad['X_min'] and s>=ad['P_min']
            assert all(sum(n for v,n in pop.items() if v.b>=i)>=ad[f'P{i}_min'] for i in (11,12))
            assert stats['pure'].get(13,0)<=ad['P13_max']
        if opt.from33:
            assert prior33(a,e,D)<=min(132,X)
        assert H!=33 or X>=fixed33().get((a,e,D),133)
        assert sum(n*joint.row(v,a)[37] for v,n in pop.items())>=0
        assert sum(n*joint.row(v,a)[36] for v,n in pop.items())>=0
        for price in joint.checked(a):
            c,h,t,f,d,x,y,w,q,l=price
            assert 67*c+H*h+a*t+E*f+D*d+X*x+s*y+w*W+q*sums[-1]+l*e<=0
    assert allowed
    e=stats['markedAA']-8*a
    assert E<=e<=D
    if H==43 and a==24:
        m=stats['markedCut']
        if m in (0,5):
            assert sum(n for v,n in pop.items() if v.b>=6 and v.h)==m//5
    return dict(stats,e=e,branch='noncolourable',scope='reduced',P=s,Q=sums[-1],
                deletions=allowed,critical_orders=orders(a,E,opt),counts=record['counts'],
                pending=['edge realisation','critical witnesses','safe sets'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--contacts',action='store_true',help='add Agent 4 objective bounds, implies selection')
    parser.add_argument('--selection',action='store_true',help='include signed Tree selection results, implies joint')
    parser.add_argument('--from33',action='store_true',help='original H was 33, implies joint')
    parser.add_argument('--joint',action='store_true',help='all five agent inputs, implies core 24, dense, boundary, overlap')
    parser.add_argument('--core',type=int,choices=(22,24),default=22)
    parser.add_argument('--dense',action='store_true',help='TenPrice strict excess')
    parser.add_argument('--boundary',action='store_true',help='order-24 transfer and Boundary24')
    parser.add_argument('--overlap',action='store_true',help='stronger comparison floors')
    parser.add_argument('--envelope',help='write inclusive extrema by H,a,E')
    parser.add_argument('--output',help='write projected JSON lines')
    parser.add_argument('--check',help='check one sparse JSON profile')
    opt = parser.parse_args()
    opt.selection |= opt.contacts
    opt.joint |= opt.from33 or opt.selection
    if opt.joint:
        opt.core,opt.dense,opt.boundary,opt.overlap=24,True,True,True
    if (opt.dense or opt.boundary) and opt.core!=24:
        parser.error('use --core 24 for --dense or --boundary')
    if opt.check:
        print(json.dumps(check(json.loads(Path(opt.check).read_text()),opt),sort_keys=True))
    else:
        catalogue(opt)


if __name__=='__main__':
    main()
