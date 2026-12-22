"""Exact prices for 33 highs at small internal excess."""
from pathlib import Path
import json
import sys
if not __debug__:
    raise SystemExit("Keep assertions enabled")
HERE = Path(__file__).resolve().parent
SOURCE=HERE.parents[1]/"order67_lower33"
sys.path.insert(0,str(SOURCE))
import Boundary
prior=Boundary.prior
V=Boundary.V
S=V.S
H=33
L=67-H
V.CASES[H]=[]
def apply(M,hi):
    assert M.H==33 and hi==20
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            total=(M.H-2*t)*(d+b)+2*(13-d)*(h-a)
            if b>=6:
                drop=(0,8,14,16)[min(r+a,3)]
                j=max(0,1+(hi-drop-14)//8)
                penalty=min(4*S.T[12][66-d-z]+16*z for z in range(j+1))
                total+=min(2*(h*h//4),h*k)-penalty
            c['allHigh']=total
        elif v[0]=='mark':
            _,x,y=v
            c['allHigh']=-2*sum(13+q[0] for p,q in ((x,y),(y,x)) if p[0]>=6)
    keys=set(M.rhs)
    for _,_,c in M.cols: keys.update(c)
    M.keys=sorted(keys,key=lambda x:(x not in M.eq,str(x)))
    return M

V.AllHigh.apply=apply
def keys(M):
    M.start = len(M.cols)
    M.keys = sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),
                    key=lambda x:(x not in M.eq,str(x)))
    assert M.eq <= set(M.keys)
    return M

def build(qmin=0,qmax=175,lo=14,hi=20,empty=False):
    M=V.system(33,14,20,24,34)
    F,G=prior.prior.deficiency()
    assert 9*58+4*76-F[17]==684
    assert min(38*w-F[w] for w in range(8,27))==-444
    assert -444-33*116+5000>=684
    old,M.cols=M.cols,[]
    n=34-(lo+qmin+4)//5
    M.rhs.update(cross=0,uncross=-qmax)
    if empty:
        M.rhs['bonus']=684
    else:
        M.rhs.update(donor=760*n,weak=760,ran=1)
    for v,s,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h,w=d-b,d+b
            g=h-a if f else a
            if g>qmax or f and 13-d+g>qmax:
                continue
            p=b,t,f,int(h==0)
            c['cross'],c['uncross']=f*g,-f*g
            c['cent']=int(g>=2)*g-f*g
            if f and b==5:
                c['ran']=1
                if empty:
                    c['noR']=-1
            if f:
                c['recv',p]=-20-g
                c['rece',p]=-20
            charge=58+min(58,G[w]) if b>=6 and h in (2,3) else 0
            if empty:
                c['bonus']=-F[w]-charge
            else:
                c['donor']=-n*(F[w]+charge)
                c['weak']=-F[w]
        elif v[0]=='mark':
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[2]:
                    c['recv',p]+=12-q[0]
                    if q[2]:
                        c['rece',p]+=12-q[0]
            if min(x[0],y[0])>=6:
                if empty:
                    c['bonus']=126
                else:
                    c['donor']=126*n
        elif v[0]=='unit':
            _,p,q=v
            if p[2]:
                c['recv',p]=-1
                if q[2]:
                    c['rece',p]=-1
        elif v[0]=='bare' and not empty:
            _,x,y=v
            for p,q in ((x,y),(y,x)):
                if p[0]==5 and p[2]:
                    u=q[0]+(q[0] if q[3] else 13)
                    c['donor']-=F[u-2]-F[u]-76
        elif v[0]=='cut':
            _,T,e,D,L=v
            if not (lo<=e<=hi and T<2*e and qmin<=D-e<=qmax):
                continue
            if empty:
                if D<T:
                    continue
                c['bonus']=5000*int(2*(D-T)>=e)
        M.add(v,s,c)
    return keys(M)

def model(qmin,qmax,empty):
    M=build(qmin,qmax,14,20,empty)
    triple=not empty and qmax<=7
    if triple:M.rhs['triple']=M.target
    for v,s,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            j=d-b-a
            if triple:
                c['triple']=87*(d+b)-f*(b==5)*(5-t)-29*j*(1-f)
                if b>=6:c['triple']+=116*prior.Q[j]-prior.penalty(b,j)
        elif triple and v[0]=='mark':
            c['triple']=14*int(min(v[1][0],v[2][0])>=6)
        elif triple and v[0]=='cut':
            c['triple']=3*546
    return keys(M)
def fee(theta,b,k,y,start):
    u=z=(0,0,1,1,1 if k==3 else 2)[y]
    if y==2 and y==start:u=0
    return 116*(y-u-z)+theta[b+u]+theta[b+z]

def selection(M,empty):
    theta=[max(0,2*(i*i+S.T[12][65-i])-8*i-564) if i>=9 else 0 for i in range(14)]
    assert theta==[0]*10+[6,16,30,50]
    old,M.cols=M.cols,[]
    M.rhs['reinsertion']=60*2*66*564
    for v,s,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            p=b,t,f,int(h==0)
            if b>=9:
                M.eq.add(('later',p))
                for j in range(h-a+1):
                    C=c.copy()
                    C['later',p]=-j
                    price=sum(fee(theta,b,k,y,h-j) for y in range(h-j,h+1))
                    C['reinsertion']=60*58*(d+b)-price*(60//(j+1))
                    M.add(v+(j,),s,C)
                continue
            c['reinsertion']=60*58*(d+b)
        if v[0]=='mark' and min(v[1][0],v[2][0])>=9:
            for p in v[1:]:c['later',p]+=1
        if v[0]=='cut':
            _,T,e,D,_=v
            cost=116*18-40*5
            if empty:cost=116*17-40*4 if 2*(D-T)<e else 116*8
            c['reinsertion']=-60*cost
        M.add(v,s,c)
    return keys(M)

def target(M,debt):
    M.rhs['previous']=M.target
    M.target=0
    old,M.cols=M.cols,[]
    for v,s,c in old:
        c['previous']=s
        x=max(0,v[2]-9) if v[0]=='vertex' else 0
        y=(v[3]-v[2] if v[0]=='cut' else 0) if debt else -x
        M.add(v,1000*y,c)
    return keys(M)


def local_check():
    from itertools import combinations,product
    theta=[0]*10+[6,16,30,50]
    assert all(2*(i*i+S.T[12][65-i])-8*i-564>=theta[i] for i in range(14))
    assert max(y-x for x,y in zip(theta,theta[1:]))==20
    # A lost marked contact can decrease a fee by at most 116.
    for b in range(9,14):
        for h in range(14-b):
            for k in range(h+1):
                for l in range(1,h+1):
                    for y in range(l,h+1):
                        assert fee(theta,b,k,y,l)-fee(theta,b,k,y-1,l-1)<=116
    # Chord symbols are absent, unselected or selected.
    for y in range(5):
        pairs=list(combinations(range(y),2))
        for z in product((-1,0,1),repeat=len(pairs)):
            t={p:c for p,c in zip(pairs,z) if c>=0}
            if any(all(p in t for p in combinations(U,2)) for U in combinations(range(y),3)):
                continue
            star=any(all(i in p for p in t) for i in range(y))
            bound=1 if y==4 and star else (0,0,1,1,2)[y]
            def least(bits):
                return min(sum(x) for x in product((0,1),repeat=y)
                           if all(1<=x[i]+x[j]+c<=2 for (i,j),c in bits.items()))
            assert least(t)<=bound
            if y==2:
                assert least(t)+least({p:1-c for p,c in t.items()})<=1

def verify(M,name,debt):
    from collections import Counter
    prices=json.loads((HERE/'small_prices'/(name+'.json')).read_text())
    # Compare a separate signed residual for each cut to the inherited verifier.
    check=M.verify(prices,False)
    scale=10**8
    bounds=V.B.LIMIT
    P={k:prices.get(str(k),0) for k in M.keys}
    if not debt:
        # Surplus per endpoint of a bare edge added in the completion.
        gain=132*P['previous']+4560*P['reinsertion']+76*P.get('weak',0)
        assert gain>=1000*scale
    base=-sum(P[k]*x for k,x in M.rhs.items())
    err=Counter()
    cuts={}
    for v,s,c in M.cols:
        z=s*scale+sum(P[k]*x for k,x in c.items())
        if v[0]=='cut':
            key=v[1:4]
            assert key not in cuts
            cuts[key]=z
        else:
            err[v[0]]=max(err[v[0]],z)
    base+=sum(bounds[k]*x for k,x in err.items())
    assert base+max(0,max(cuts.values()))==check
    return {k:(base+r)//(1000*scale) for k,r in cuts.items()}

def replay():
    import csv,io
    local_check()
    rows=[]
    X={}
    Q={}
    for i,(lo,hi,empty) in enumerate(((0,7,False),(8,170,False),(0,170,True))):
        M=target(selection(model(lo,hi,empty),empty),False)
        sols=verify(M,'x'+str(i),False)
        print('Case',i,'X >=',-max(sols.values()))
        for key,val in sols.items():
            assert (empty,key) not in X
            X[empty,key]=(-val,i)
    for empty in (False,True):
        M=target(selection(model(0,170,empty),empty),True)
        sols=verify(M,'q'+str(int(empty)),True)
        print('P=0',empty,'q <=',max(sols.values()))
        for key,val in sols.items():Q[empty,key]=val
    expected={(empty,(a,e,D))
              for e in (14,16,18,20) for a in range(24,min(35,2*e))
              for D in range(e,5*a+1) for empty in (False,True)
              if not empty or D>=a}
    assert set(X)==set(Q)==expected and len(expected)==8106
    for (empty,key),(lower,i) in sorted(X.items()):
        T,e,D=key
        cap=Q[empty,key]
        status='debt' if D-e>cap else 'X' if lower>132 else 'open'
        rows.append([T,e,D,int(empty),lower,cap,'x'+str(i),status])
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(['a','e','D','P_zero','X_min','q_max','selection','status'])
    w.writerows(rows)
    path=HERE/'SmallProfiles.csv'
    if '--write' in sys.argv:path.write_text(buf.getvalue())
    assert path.read_text()==buf.getvalue()
    assert sum(r[-1]=='open' for r in rows)==440
    for e,x,q,x0,q0 in ((14,36,14,60,14),(16,38,13,62,12),
                        (18,39,12,65,10),(20,44,10,68,7)):
        left=[r for r in rows if r[1]==e and r[-1]=='open']
        zero=[r for r in left if r[3]]
        assert min(r[4] for r in left)==x and max(r[2]-e for r in left)==q
        assert min(r[4] for r in zero)==x0 and max(r[2]-e for r in zero)==q0
        print('e',e,'open',len(left),'X >=',min(r[4] for r in left),'q <=',max(r[2]-e for r in left))

if __name__=='__main__':
    replay()
