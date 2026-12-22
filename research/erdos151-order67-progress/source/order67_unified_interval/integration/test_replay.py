"""Check the archived projections and optionally all JSON lines produced with --contacts."""
from collections import defaultdict
from copy import deepcopy
import csv
import json
from pathlib import Path
import sys
from types import SimpleNamespace
from unittest.mock import patch

import scan
import selection
from model import penalty, THETA
from original import fixed33
from scan import HERE


def reject(f):
    try:
        f()
    except AssertionError:
        return
    raise RuntimeError('accepted a corrupted input')


def smoke():
    for w in range(27):
        assert 2*penalty(w)==min(THETA[i]+THETA[w-i] for i in range(14) if 0<=w-i<=13)
        if w:
            assert 0<=penalty(w)-penalty(w-1)<=7
    assert penalty(18)==0
    assert len(fixed33())==874 and {e for _,e,_ in fixed33()}==set(range(14,29,2))
    assert len(selection.read())==79400 and len(selection.contacts())==66
    opt=SimpleNamespace(core=24,dense=True,boundary=True,overlap=True,
                        joint=True,selection=True,contacts=True,from33=False)
    sample=json.loads((HERE/'profile43.json').read_text())
    checked=scan.check(sample,opt)
    assert tuple(checked[k] for k in ('H','a','E','D','e','X','W','Q'))==(43,24,20,20,20,87,1360,38738)
    reject(lambda: scan.check(dict(sample,scope='original'),opt))
    reject(lambda: scan.check(dict(sample,branch='colourable'),opt))
    bad=deepcopy(sample)
    bad['counts'][-1][3]-=1
    reject(lambda: scan.check(bad,opt))
    for index,value in [(11,-1),(0,1)]:
        y=[0]*29
        y[index]=value
        with patch.object(scan.json,'loads',return_value={'24':[y]}):
            scan.verify.cache_clear()
            reject(lambda: scan.verify(24))
    scan.verify.cache_clear()
    assert scan.interval([(1,0,0,0,0)],0,0,43) is None
    assert scan.interval([(5,-2,0,0,0)],0,0,43)[0]==3
    print('Profile, selection, penalty, corruption and rounding checks passed.')


def summary(name):
    rows={}
    for line in (HERE/(name+'.txt')).read_text().splitlines()[1:]:
        h,n,j,e,d,x,y,p,b=map(int,line.split()[:9])
        assert h not in rows and n>0
        rows[h]=(n,j,e,d,x,y,p,b)
        if name in ('Selected','Combined','Transfer'):
            assert x>=64 and x>=h+27 and (b>=12 or x>=67)
    assert list(rows)==list(range(33,44))
    print(name,'states',sum(r[0] for r in rows.values()),'records',sum(r[1] for r in rows.values()))
    return rows


def envelopes(name,rows):
    records=defaultdict(int)
    out={}
    with (HERE/name).open(newline='') as f:
        for r in csv.DictReader(f):
            h,a,t,e=(int(r[k]) for k in ('H','a','T','E'))
            assert a+e==t and int(r['r'])==67-h-a and r['core_orders']
            records[h]+=int(r['records'])
            assert (h,a,e) not in out
            out[h,a,e]=r
    assert {h:r[1] for h,r in rows.items()}==dict(records)
    print(name,'groups',len(out))
    return out


def detailed(path,summary_rows,env):
    states=defaultdict(set)
    groups=defaultdict(list)
    with Path(path).open() as f:
        for line in f:
            r=json.loads(line)
            h,a,e,d,u,j=(r[k] for k in ('H','a','E','D','e','j'))
            assert h+a+r['r']==67 and e<=u<=d and e%2==u%2==0
            assert r['T']==a+e and 'contacts' in r['switches'] and not r['from33']
            assert h!=33 or (a,u,d) in fixed33()
            lo,hi=r['X']
            p,q=r['P']
            b=r['pure']['pop11_min']
            assert lo<=hi and b<=q and p<=q and lo<=4*q and hi>=p
            assert lo>=max(64,h+27) and (b>=12 or lo>=67)
            assert r['critical_orders'] and r['pure']['pop10']==[p,q]
            states[h].add((a,e,d))
            groups[h,a,e].append((d,u,j,lo,hi,p,q,b))
    assert set(groups)==set(env)
    for key,vals in groups.items():
        row=env[key]
        assert len(vals)==len({r[:3] for r in vals})==int(row['records'])
        for field,index,op in [('D_low',0,min),('D_high',0,max),('X_low',3,min),
                               ('X_high',4,max),('P_low',5,min),('P_high',6,max),
                               ('eleven_low',7,min)]:
            assert int(row[field])==op(r[index] for r in vals)
        assert set(map(int,row['deletions'].split('/')))=={r[2] for r in vals}
    assert {h:len(v) for h,v in states.items()}=={h:r[0] for h,r in summary_rows.items()}
    print('Detailed combined catalogue matches all groups.')


if __name__=='__main__':
    smoke()
    tables=[summary(n) for n in ['Base','Joint','Selected','Combined','Transfer']]
    for h in range(33,44):
        b,j,s,c,t=(v[h] for v in tables)
        assert b[0]>=j[0]>=s[0]>=c[0] and s[0]>=t[0]
        assert b[4]<=j[4]<=s[4]<=c[4] and t[2]<=28
    envelopes('envelope.csv',tables[2])
    env=envelopes('combined.csv',tables[3])
    if len(sys.argv)>1:
        detailed(sys.argv[1],tables[3],env)
