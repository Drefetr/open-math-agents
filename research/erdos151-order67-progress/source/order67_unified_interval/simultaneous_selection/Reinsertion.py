"""Reinsert high vertices after any number of active deletions at H=33."""
import csv
import io
import json
import sys
from collections import Counter
from pathlib import Path
if not __debug__:
    raise SystemExit('Keep assertions enabled')
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'order67_lower33'))
import Upper32 as U
V=U.V
theta=[0]*10+[6,16,30,44]
def fee(theta,b,k,y,start):
    u=z=(0,0,1,1,1 if k==3 else 2)[y]
    if y==2 and y==start:u=0
    return 116*(y-u-z)+theta[b+u]+theta[b+z]
def model(H=33):
    V.CASES[H]=[]
    V.deletion_table=U.table
    M=V.system(H,14,102,24,34)
    old,M.cols=M.cols,[]
    M.rhs['old']=M.target
    M.rhs['reinsertion']=40*M.target
    M.target=0
    for v,s,c in old:
        c['old']=s
        x=0
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            p=b,t,f,int(h==0)
            x=-1000*max(0,b-9)
            if b>=9:
                M.eq.add(('later',p))
                for j in range(h-a+1):
                    C=c.copy()
                    C['later',p]=-j
                    price=sum(fee(theta,b,k,y,h-j) for y in range(h-j,h+1))
                    C['reinsertion']=60*58*(d+b)-price*(60//(j+1))
                    M.add(v+(j,),x,C)
                continue
            c['reinsertion']=60*58*(d+b)
        if v[0]=='mark' and min(v[1][0],v[2][0])>=9:
            for p in v[1:]:c['later',p]+=1
        if v[0]=='cut':c['reinsertion']=40*s
        M.add(v,x,c)
    M.start=len(M.cols)
    M.keys=sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=lambda x:(x not in M.eq,str(x)))
    return M

def check_lost_spoke():
    assert max(y-x for x,y in zip(theta,theta[1:]))==14
    assert theta==U.THETA
    for b in range(6,14):
        for h in range(min(4,13-b)+1):
            for k in range(h+1):
                for l in range(1,h+1):
                    for y in range(l,h+1):
                        assert fee(theta,b,k,y,l)-fee(theta,b,k,y-1,l-1)<=116

def bounds(M,name):
    P=json.loads((HERE/name).read_text())
    scale=V.B.SCALE
    upper=M.verify(P,False)
    # Endpoints of edges added by the completion are covered.
    assert 132*(P['old']+40*P['reinsertion'])>=1000*scale
    p={k:P.get(str(k),0) for k in M.keys}
    fixed=-sum(p[k]*x for k,x in M.rhs.items())
    errors=Counter()
    residual={}
    for v,s,c in M.cols:
        z=s*scale+sum(p[k]*x for k,x in c.items())
        if v[0]=='cut':
            _,a,e,D,L=v
            key=a,e,D
            assert key not in residual
            residual[key]=z
        else:
            errors[v[0]]=max(errors[v[0]],z)
    fixed+=sum(V.B.LIMIT[k]*x for k,x in errors.items())
    assert fixed+max(0,max(residual.values()))==upper
    assert set(residual)=={(a,e,D) for a in range(24,68-M.H) for e in range(14,103,2)
                           for D in range(e,5*a+1) if 2*e>a}
    result={key:-((fixed+r)//(scale*1000)) for key,r in residual.items()}
    return result

def replay():
    check_lost_spoke()
    M=model()
    first=bounds(M,'ReinsertionEarly.json')
    second=bounds(M,'ReinsertionPrice.json')
    result={key:max(first[key],second[key]) for key in first}
    table=io.StringIO()
    w=csv.writer(table,lineterminator='\n')
    w.writerow(['a','e','D','X_min','status','price'])
    for (a,e,D),bound in sorted(result.items()):
        w.writerow([a,e,D,bound,'X' if bound>132 else 'passes_X','early' if first[a,e,D]>=bound else 'later'])
    path=HERE/'ReinsertionProfiles.csv'
    if '--write' in sys.argv:path.write_text(table.getvalue())
    assert path.read_text()==table.getvalue()
    print('Profiles',len(result),'X-only exclusions',sum(n>132 for n in result.values()))
    floors=[min(n for (a,j,D),n in result.items() if j==e) for e in range(14,103,2)]
    print('X floors at even e from 14 through 102',floors)
    assert floors[:17]==[37,41,43,48,52,57,60,64,68,72,76,76,55,58,63,64,67]
    assert min(floors)>=37 and min(floors[4:17])>=52

if __name__=='__main__':
    replay()
