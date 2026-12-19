"""Rebuild the disjoint H=36 ledger after the witness and boundary checks."""
from Prices import *
from Final import end
from io import StringIO

def floor_orders(a,E):
    return tuple(n for n,f in [(27,34),(28,26),(29,24),(30,22),(31,24)]
                 if n<=a and f+8*(a-n)-2*((a-n)**2//3)<=E)

def counts(keys):
    return (len({k[:3] for k in keys}),len({k[:2] for k in keys}),
            len(keys),sum(x.bit_count() for x in keys.values()))

def save(name,header,rows,write):
    buf=StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    raw=buf.getvalue().encode()
    if write:(here/name).write_bytes(raw)
    assert (here/name).read_bytes()==raw,name

def certify(data,trace,write):
    db=hist()
    assert counts(db)==(423,45,1687,9422)
    assert all(18<=E<=52 and 0<E<=e<=D and not E%2 and not e%2
               and (E<=42 or a-min(orders(a,E))+1>2)
               and 1<=j<=min(4,a-26) and min(bits(x))>=81
               for (a,E,D,e,j),x in db.items())
    detail,single,last=json.loads(gzip.decompress((here/'Closure.json.gz').read_bytes()))
    cuts=[]
    stage=[['Round17',*counts(db)]]
    live=db
    def keep(label,new):
        nonlocal live
        assert new.keys()<=live.keys()
        for k,x in sorted(live.items()):
            y=new.get(k,0)
            assert y&~x==0
            if x!=y:cuts.append([36,*k,x^y,label])
        live=new
        stage.append([label,*counts(live)])
    def projection(label,rows):
        masks=defaultdict(int)
        for (k,X,m,c,S,T),v,b in rows:
            assert b>=0 and db[k]>>X&1
            masks[k]|=1<<X
        keep(label,dict(masks))
    keep('A27',{k:x for k,x in db.items() if k[0]!=27})
    projection('Exterior',[(t,v,140) for t,v,_,_ in data])
    projection('Shared',[(t,v,b) for t,v,b,_ in data if b is not None])
    R=[(t,v,b) for t,v,_,b in data if b is not None]
    projection('Roots',R)
    def possible(k):
        a,E,D,e,j=k
        return any(a-n>=j-1 for n in floor_orders(a,E))
    R=[row for row in R if possible(row[0][0])]
    projection('Witness',R)
    Z=defaultdict(list)
    for t,v,b in R:
        k,X,m,c,S,T=t
        a,E,D,e,j=k
        assert a==31
        if j>=2:Z[a,m,j,a-min(orders(a,E))+1].append((v,b))
    assert set(Z)=={tuple(g) for g,_ in detail} and len(Z)==len(detail)==4
    for g,p in detail:
        assert not filter_options(tuple(g),Z[tuple(g)],p,2,trace)
    R=[row for row in R if row[0][0][-1]==1]
    projection('Long',R)
    Z=defaultdict(list)
    for (k,X,m,c,S,T),v,b in R:
        a,E,D,e,j=k
        assert m==c==S==T==0 and 24<=E<=e<=26 and orders(a,E)==(31,)
        assert 7*E<6*a
        Z[e,D].append((v,b))
    assert set(Z)=={tuple(g) for g,_ in single} and len(Z)==len(single)==4
    g=(31,0,1,1)
    passed={}
    for key,p in single:
        local=[]
        for v,b in filter_options(g,Z[tuple(key)],p,3,local):passed[id(v)]=b
        for line in local:line[4]='3-'+'-'.join(map(str,key))
        trace.extend(local)
    R=[(t,v,passed[id(v)]) for t,v,b in R if id(v) in passed]
    projection('Single',R)
    final={}
    for (k,X,m,c,S,T),v,b in R:
        assert k==(31,24,24,24,1) and m==c==S==T==0 and width_C(g,v)==534
        assert X not in final
        final[X]=v,b
    assert set(final)=={95,97,98,99}
    target={(X,K) for X in final for K in range(6,10)}
    margins=[]
    for X,K,B,p in sorted(last):
        target.remove((X,K))
        v,b=final[X]
        assert b<=B and type(B)==int
        problem=end(*g,-v['upper'],B,534,K)
        q=value(planes(*problem,p,10**16),v)
        assert q>0
        margins.append((X,K,-v['upper'],b,B,q,-q//(2*10**16)))
    assert not target
    keep('Doubles',{})
    # Independently expand the disjoint masks into explicit keys and X values.
    original={(36,*k,X) for k,x in db.items() for X in range(145) if x>>X&1}
    assert len(original)==9422
    for *k,x,reason in cuts:
        assert x>0
        for X in bits(x):original.remove((*k,X))
    remain=[(36,*k,x,*extrema(x)) for k,x in sorted(live.items())]
    for *k,x,lo,hi,near in remain:
        for X in bits(x):original.remove((*k,X))
    assert not original and not remain
    save('Removed.csv','H a E D e j removed_mask certificate',cuts,write)
    save('After.csv','H a E D e j Xmask Xmin Xmax near',remain,write)
    save('Groups.csv','H a U I j witness_orders last_witness_orders records pairs',[],write)
    save('Counts.csv','stage states groups records pairs',stage,write)
    save('Prices.csv','a m j hit layer index Wcap Bcap WCcap prices_B input_options kept_options',trace,write)
    save('Final.csv','X K Wcap prior_Bcap Bcap margin implied_Bcap',margins,write)
    for row in stage: print(*row)
    print('Final subcases',len(margins),'maximum implied B',max(row[-1] for row in margins))
    print('Exact mask partition verified')
if __name__=='__main__':
    assert sys.argv[1:] in ([],['--write'])
    trace=[]
    certify(list(run(trace)),trace,bool(sys.argv[1:]))
