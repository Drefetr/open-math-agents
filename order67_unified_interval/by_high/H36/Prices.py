"""Replay integer separation prices on all options in a domain."""
from Domains import *
from Tight import sharpen
from Detailed import detailed
from All import summed
import json

def width_C(g,v):
    a,m,j,hit=g
    r=31-a
    return 18*a-2*v['D']+v['e']+min(10*r+v['S'],26*r-v['S'])+26*m-v['T']

def read():
    return [{tuple(g):vv for g,vv in layer}
            for layer in json.loads(gzip.decompress((here/'Separation.json.gz').read_bytes()))]

def filter_options(g,start,chain,level,trace=None):
    a,m,j,hit=g
    previous=None
    R=start
    for ix,record in enumerate(chain):
        U,B,*more,bb,p=record
        assert R and type(bb)==bool and all(type(x)==int for x in (U,B,*more))
        assert all(v['upper']>=-U and b<=B for v,b in R)
        if level:
            if level>=2:assert (a==31 and m<=1)
            assert len(more)==1 and a in (30,31)
            assert all(width_C(g,v)<=more[0] for v,b in R)
            if hit==1:assert all(v['D']<=a-1 and v['e']>=20 for v,b in R)
        else:assert not more
        if previous!=(U,B,more):
            system=(basis,sharpen,detailed,summed)[level](*g,U,B,*more)
            previous=U,B,more
        bill=planes(*system,p,10**16 if bb else 0)
        nxt=[]
        for v,b in R:
            q=value(bill,v)
            if q>0:continue
            nxt.append((v,min(b,-q//(2*10**16)) if bb else b))
        if trace is not None:
            trace.append([*g,level,ix,U,B,*[more[0] if more else ''],int(bb),len(R),len(nxt)])
        R=nxt
    return R

def run(trace=None):
    base,tight=read()
    assert set(choices())==set(base) and set(tight)<=set(base)
    for g,options in sorted(choices().items()):
        R=[(v,140) for *_,v in options]
        survived={}
        for n,layer in enumerate((base,tight)):
            R=filter_options(g,R,layer.get(g,[]),n,trace)
            survived[n]={id(v):b for v,b in R}
        for k,X,c,S,T,v in options:
            yield (k,X,g[1],c,S,T),v,survived[0].get(id(v)),survived[1].get(id(v))
