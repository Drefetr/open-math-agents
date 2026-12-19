"""Rebuild H36 from the pinned records and the collision-free price files."""
import csv
import sys
from collections import defaultdict
from io import StringIO

from Domains import bits, here, hist, orders, placements
from Prices import FINAL, LAYERS, check_final, check_regular, group, layer


def counts(keys):
    return (len({k[:3] for k in keys}),len({k[:2] for k in keys}),
            len(keys),sum(x.bit_count() for x in keys.values()))


def save(name,header,rows,write):
    buf=StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    raw=buf.getvalue().encode()
    if write:
        (here/name).write_bytes(raw)
    assert (here/name).read_bytes()==raw,name


def certify(write=False):
    db=hist()
    assert counts(db)==(423,45,1687,9422)
    assert all(18<=E<=52 and 0<E<=e<=D and not E%2 and not e%2
               and 1<=j<=min(4,a-26) and min(bits(x))>=82
               for (a,E,D,e,j),x in db.items())
    cuts=[]
    stage=[['Round17',*counts(db)]]
    live=db

    def keep(label,new):
        nonlocal live
        assert new.keys()<=live.keys()
        for k,x in sorted(live.items()):
            y=new.get(k,0)
            assert y&~x==0
            if x!=y:
                cuts.append([36,*k,x^y,label])
        live=new
        stage.append([label,*counts(live)])

    def project(label,rows):
        masks=defaultdict(int)
        for (k,X,m,c,S,T),v in rows:
            assert db[k]>>X&1 and v['x']==X and m<=15
            masks[k]|=1<<X
        keep(label,dict(masks))

    assert {k:x for k,x in db.items() if k[0]==27}=={(27,34,46,34,1):1<<88}
    keep('A27',{k:x for k,x in db.items() if k[0]!=27})
    R=list(placements())
    assert len({t for t,v in R})==len(R)==109105
    project('Exterior',R)
    assert counts(live)==(401,41,1570,8717)
    # Just before the last greedy deletion, at least one witness misses
    # all j-1 earlier vertices. Its order need not be the union order.
    feasible={k for k in live if any(k[0]-n>=k[4]-1 for n in orders(*k[:2]))}
    R=[(t,v) for t,v in R if t[0] in feasible]
    assert len(R)==17252
    project('Witness',R)
    trace=check_regular(R)
    final=check_final(R)
    # The layers are disjoint on placements. Project only after accounting
    # for every surviving choice of the same record and X.
    for i,label in enumerate(LAYERS):
        R=[(t,v) for t,v in R if t[0]==FINAL or layer(group(t,v))!=i]
        project(label,R)
    assert live=={FINAL:sum(1<<X for X in range(85,105))}
    keep('Doubles',{})
    # Expand masks independently, detecting duplicate removals and omissions.
    original={(36,*k,X) for k,x in db.items() for X in range(145) if x>>X&1}
    assert len(original)==9422
    for *k,x,reason in cuts:
        assert x>0
        for X in bits(x):
            original.remove((*k,X))
    assert not original and not live
    save('Removed.csv','H a E D e j removed_mask certificate',cuts,write)
    save('After.csv','H a E D e j Xmask Xmin Xmax near',[],write)
    save('Groups.csv','H a U I j witness_orders last_witness_orders records pairs',[],write)
    save('Counts.csv','stage states groups records pairs',stage,write)
    save('Prices.csv','a m j hit split layer index Wcap Bcap WCcap placements min_margin implied_Bcap',trace,write)
    save('Final.csv','K Xmin Xmax index Wcap Bcap live_X min_margin implied_Bcap',final,write)
    for row in stage:
        print(*row)
    print('Integer prices',len(trace)+len(final),'including',len(final),'covering 80 final cases')
    print('Exact mask partition verified')


if __name__=='__main__':
    assert sys.argv[1:] in ([],['--write'])
    certify(bool(sys.argv[1:]))
