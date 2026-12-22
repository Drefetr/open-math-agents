"""Project the lower-frontier certificates onto (H,a,e,D,Delta).
Costs and every comparison here are integral. No solver is needed.
"""
from collections import defaultdict
import csv
from io import StringIO
import local
import audit
import json
from pathlib import Path
import sys
from coverage import prices

if not __debug__:
    raise SystemExit("Run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'order67_lower33'))
import Upper32 as U
V = U.V
NEG = -10**30

def model(H):
    # Use only the high-independent weighted deletion table, not any
    # H=32-specific selection or initial width bound.
    V.CASES[H] = []
    V.deletion_table = U.table
    M = V.system(H,14,78,24,34)
    assert M.target == 87*1336
    assert M.rhs == {'H':H,'L':67-H,'one':1}
    return M

def envelope(n,cost):
    """Max-plus convolution of one inactive vertex, retaining total defect."""
    dp = [{0:0}]
    for _ in range(n):
        row = {}
        for d,w in dp[-1].items():
            for i,y in cost.items():
                row[d+i] = max(row.get(d+i,NEG), w+y)
        dp.append(row)
    return dp

def active(n,cost):
    """Max-plus convolution of active vertices with marked excess and debt."""
    dp = {(0,0):0}
    for k in range(1,n+1):
        row = {}
        for (x,d),v in dp.items():
            for (i,y),w in cost.items():
                if x+i>78: continue
                key = (x+i,d+y)
                score = v+w
                if score>row.get(key,NEG): row[key]=score
        dp = row
        if k>=24: yield k,row

def project(M,weights):
    H=M.H
    width=weights['weighted']
    assert type(width)==int and width>=0
    assert set(weights)<=set(map(str,M.keys))|{'weighted'}
    P={k:weights.get(str(k),0) for k in M.keys}
    assert all(type(p)==int and (p>=0 or k in M.eq) for k,p in P.items())
    constant = -width*M.target-sum(P[k]*v for k,v in M.rhs.items())
    errors=defaultdict(int)
    pieces=[(defaultdict(lambda:NEG),defaultdict(lambda:NEG),[NEG]) for _ in range(2)]
    cuts=defaultdict(list)
    for v,s,c in M.cols:
        u=s*width + sum(P[k]*z for k,z in c.items())
        assert type(u)==int and abs(u)<10**23
        if v[0]=='cut':
            _,a,e,D,_=v
            cuts[a].append((e,D,u))
        elif v[0]=='vertex':
            _,d,b,t,k,f,p,j=v
            for reduced,(A,I,B) in enumerate(pieces):
                if reduced and (d<6 or 0<d-b<5): continue
                if f:
                    key=(j-8,5-b)
                    assert 0<=key[0]<=key[1]<=5
                    A[key]=max(A[key],u)
                elif b<6: I[6-b]=max(I[6-b],u)
                else: B[0]=max(B[0],u)
        else:
            errors[v[0]]=max(errors[v[0]],u)
    constant+=sum(V.B.LIMIT[k]*z for k,z in errors.items())
    out={}
    assert pieces[0][0]==pieces[1][0]
    tables=dict(active(67-H,pieces[0][0]))
    if '--audit' in sys.argv: audit.verify_active(pieces[0][0],tables,67-H)
    for reduced,(A,I,B) in enumerate(pieces):
        dp=envelope(43-H,I)
        if '--audit' in sys.argv: audit.verify_inactive(I,dp)
        for a,table in tables.items():
            r=67-H-a
            for e,D,z in cuts[a]:
                if (e,D) not in table:continue
                base=constant+H*B[0]+table[e,D]+z
                mask=sum(1<<(d-r) for d,v in dp[r].items() if base+v>=0)
                if mask:out[reduced,a,e,D]=mask
    return out

def states(H,certs,rows):
    M=model(H)
    surviving=None
    for pr in certs:
        new=project(M,pr)
        if surviving is None: surviving=new
        else: surviving={k:s&new[k] for k,s in surviving.items() if new.get(k,0)&s}
    for (mode,a,e,D),mask in sorted(surviving.items()):
        if 2*e<=a or (a==24 and not 20<=e<=24): continue
        r=67-H-a
        assert mask>0 and mask.bit_length()<=5*r+1
        if e%2 or D<e: raise ValueError()
        options=list(local.support(rows,mode,H,a,e,D))
        if not options:continue
        umask=sum(1<<u for u,_,_,_ in options)
        yield mode,a,e,D,mask,umask,min(x[2] for x in options),max(x[3] for x in options)

def run():
    certs=json.loads((HERE/'prices.json').read_text())
    rows=prices()
    U.check_links()
    allrows=[]
    for H in range(33,44):
        hs=list(states(H,certs[str(H)],rows))
        for mode in range(2):
            sub=[z for z in hs if z[0]==mode]
            print(H,mode,len(sub),'max e',max((z[2] for z in sub),default=None),
                  'max Delta',max((67-H-z[1]+z[4].bit_length()-1 for z in sub),default=None),
                  'max D+Delta',max((z[3]+67-H-z[1]+z[4].bit_length()-1 for z in sub),default=None),
                  flush=True)
        for mode,a,e,D,mask,umask,lo,hi in hs:
            allrows.append((mode,H,67-H-a,a,e,D,mask,umask,lo,hi))
    return allrows


def compare(name,header,rows):
    f=StringIO()
    w=csv.writer(f,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    path=HERE/name
    if '--write' in sys.argv:
        path.write_bytes(f.getvalue().encode())
    assert path.read_bytes()==f.getvalue().encode(),name
    print(name,len(rows),'rows verified')


if __name__=='__main__':
    compare('profiles.csv','reduced H r a e D defect_mask slack_mask K_min K_max',run())
