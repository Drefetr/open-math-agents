"""Audit the origin partition, join whole-parent proofs, and project the path lemma."""
import csv
from collections import Counter,defaultdict,namedtuple
from Pair5 import read, save, HERE, V3, V4, decode, projections, unrestricted, bits

V5=V4.parent/'round5'
SEL=HERE.parent
TR=SEL/'transition'
if not __debug__:
    raise RuntimeError("Enable assertions")


def path(a,E):
    return 26<=a<=31 and E<=18 and 64*a>102*E


def coverage():
    initial=list(read(SEL/'Original33.csv'))
    left=Counter(z[:3] for z in initial if z.status=='open')
    assert (len(initial),sum(left.values()),len(left))==(24122,551,514)
    origins={i:r[:3] for i,r in enumerate(read(SEL/'Open33.csv'))}
    assert len(origins)==514 and set(origins.values())==set(left)
    before=set(origins)
    old={}
    for tag,count in zip(('',2,3,4,5),(179,165,141,125,119)):
        now={}
        for v in read(TR/f'Original{tag}.csv'):
            assert v.id not in now and origins[v.id]==v[1:4]
            now[v.id]=v.outcome
        assert set(now)==set(origins)
        after={i for i in now if now[i]=='open'}
        assert after<=before and len(after)==count
        for i in before-after:old[i]='Original'+str(tag)+'/'+now[i]
        before=after
    with (SEL/'round3/Parents.csv').open() as src:
        rows=csv.reader(src)
        Parent=namedtuple('Parent',[h.replace('-','_') for h in next(rows)])
        parents={int(r[0]):Parent(*map(int,r)) for r in rows}
    assert set(parents)==before
    live=set()
    for i,v in parents.items():
        assert v[1:4]==origins[i] and v.total==sum(v[6:])
        if v.open:
            live.add(i)
        elif v.Stars==v.total:old[i]='Stars'
        elif v.Three==v.total:old[i]='Three'
        else:
            assert i in (424,425) and v.Pages+v.Pair==v.total
            old[i]='Pages+Pair'
    assert len(live)==92
    proofs={}
    for proof,count in (('Order31',6),('Surplus',78)):
        table=list(read(HERE/(proof+'.csv')))
        assert len(table)==count
        for v in table:
            assert v.id in live and v.id not in proofs and v.outcome=='excluded'
            assert origins[v.id]==v[1:4]
            proofs[v.id]=proof
    residual=live-proofs.keys()
    assert residual=={114,179,228,229,277,278,327,328}
    for i in residual:
        a,e0,d=origins[i]
        assert e0==16 and 8<=d-e0<=9 and path(a,e0)
        proofs[i]='PathRank'
    assert proofs.keys()==live and len(old)==422
    return origins,left,parents,old,proofs


def size(table):
    return (len({k[:4] for k in table}),len({k[:3] for k in table}),len(table),
            sum(x.bit_count() for x in table.values()))


def original34():
    out=[]
    passed={}
    n=m=0
    for row in read(HERE/'Original34.csv'):
        h,a,e=row[:3]
        assert h==34
        initial,ret=decode(row.inputD0),decode(row.retainedD0)
        assert not ret&~initial
        # The order-25 floor, PathRank, Stars and strict density give
        # individual excess >=18 on the entire low-order range.
        reason=('Floor18' if e<18 else 'PathRank' if path(a,e) else 'keep')
        final=ret if reason=='keep' else 0
        passed[a,e]=final
        out.append((h,a,e,hex(ret),hex(final),reason))
        n+=ret.bit_count()
        m+=final.bit_count()
    save('Parents34.csv','H0 a e0 inputD0 retainedD0 certificate',out)
    assert n==1880
    print('Original34',n,m,'first triple',
          min((a,e,next(bits(x))) for (a,e),x in passed.items() if x))
    return passed


def transfer():
    original=original34()
    base={}
    for v in read(V5/'Records.csv.gz'):
        k=v[:6]
        assert k not in base and not v.retained_Xmask & ~v.input_Xmask
        if v.retained_Xmask:base[k]=v.retained_Xmask
    assert sum(x.bit_count() for x in base.values())==422877
    cuts={k:m for k,m in base.items() if path(k[1],k[2])}
    reason={k:'PathRank.md' for k in cuts}
    for k,x in base.items():
        h,a,E,D,e,j=k
        if h==34 and k not in cuts:
            if not original[a,e]>>D&1:
                cuts[k]=x
                reason[k]='Original34.md'
    print('Record exclusions',Counter(reason.values()))
    assert all(34<=k[0]<=41 for k in cuts)
    save('RecordCuts.csv','H a E D e j input_Xmask retained_Xmask certificate',
         ((*k,x,0,reason[k]) for k,x in sorted(cuts.items())))
    out=[]
    for h in [*range(34,42),'all']:
        before={k:x for k,x in base.items() if h=='all' or k[0]==h}
        after={k:x for k,x in before.items() if k not in cuts}
        out.append((h,*size(before),*size(after)))
        if h==34:
            key=min(after)
            print('First retained reduced H34',key,tuple(bits(after[key])))
    save('Transfer.csv','H states groups records record_X states_after groups_after records_after record_X_after',out)
    print('Transfer',out[0],out[-1])
    return base


def audit():
    origins,left,parents,old,proofs=coverage()
    base=transfer()
    relations=defaultdict(dict)
    for key,x,y in read(HERE/'Relations.csv.gz'):
        assert x not in relations[key] and key and decode(y)
        relations[key][x]=decode(y)
    assert len(relations)==13820
    ids=defaultdict(Counter)
    counts=defaultdict(Counter)
    effects=defaultdict(set)
    transports=set()
    final=[]
    for v,p in zip(read(HERE/'Compatibility.csv.gz'),read(V3/'Paired3.csv.gz'),strict=True):
        assert v.transport not in transports and v.transport==p.transport
        transports.add(v.transport)
        assert (v.a,v.e0,v.D0)==origins[v.id]
        assert (v.id,v.H,v.a,v.E,v.D,v.e,v.c,v.n,v.reverseH,v.reverseD)==p[1:11] and v.j==1
        L,R,S,Z,T=map(decode,v[20:25])
        assert (Z,T,L,R,S)==tuple(map(decode,p[-5:]))
        assert v.inputPairs==projections(unrestricted(L,R,S))[3]
        for h,d,mask in ((v.H,v.D,L),(v.reverseH,v.reverseD,R)):
            assert not mask & ~base[h,v.a,v.E,d,v.e,1]
        rel=relations[v.jointRelation]
        a,b,s,n=projections(tuple(rel.items()))
        assert not (a&~L or b&~R or s&~S) and n==v.jointPairs>0
        if v.relationID:
            assert v.relationID==v.jointRelation and (a,b,s)==tuple(map(decode,(v.Xmask,v.reverseXmask,v.sumMask)))
        cert=proofs[v.id]
        direct=path(v.a,v.E)
        if cert=='PathRank':assert direct
        for group,ok in (('all',True),('zero',v.c==0),('positive',v.c>0)):
            if not ok:continue
            for tag,inc,npairs in [('input',True,v.inputPairs),('joint',True,n),
                ('joint_board',not v.boardExcluded,n),('path_only',not direct,v.inputPairs),
                ('joint_board_order31',bool(v.relationID),n),
                ('joint_board_order31_surplus',bool(v.relationID) and cert=='PathRank',n),
                ('final',False,0)]:
                key=group,tag
                counts[key]['routes']+=int(inc)
                if inc:
                    counts[key]['pairs']+=npairs
                    effects[key].add(v.id)
        c=ids[v.id]
        c['total']+=1
        c['zero']+=int(not v.c)
        c['path']+=direct
        c['board']+=v.boardExcluded
        c['input']+=v.inputPairs
        c['joint']+=n
        c['failed']+=int(cert in ('Order31','Surplus') or direct)
        final.append((*v[:26],v.jointRelation,n,hex(a),hex(b),hex(s),int(direct),v.boardExcluded,
                      cert+'.md',0,'0x0','0x0','0x0','0x0','0x0',0))
    assert set(ids)==set(proofs) and len(transports)==53860
    assert all(v['total']==v['failed']==parents[i].open for i,v in ids.items())
    assert sum(v['zero'] for v in ids.values())==42741 and all(v['zero'] for v in ids.values())
    assert sum(v['board'] for v in ids.values())==1866
    assert sum(v['path'] for v in ids.values())==52042
    assert sum(v['joint'] for v in ids.values())==51376605
    assert sum(v['input'] for v in ids.values())==58318087
    header=('transport id e0 D0 H a E D e j reverseH reverseD c n c0 plusAA plusAO signedD reverseSignedD supportID '
            'inputXmask inputReverseXmask inputSumMask inputZ0mask inputT0mask inputPairs '
            'jointRelation jointPairs jointXmask jointReverseXmask jointSumMask pathExcluded boardExcluded '
            'certificate relationID Xmask reverseXmask sumMask z0mask t0mask pairs')
    save('Pairs5.csv.gz',header,final)
    decision=old|proofs
    save('Parents5.csv','id a e0 D0 open_variants routes zero_routes path_excluded board_excluded input_pairs joint_pairs retained_routes certificate',
         ((i,*k,left[k],*(ids[i][j] for j in ('total','zero','path','board','input','joint')),0,decision[i])
          for i,k in origins.items()))
    stages=[(*key,v['routes'],len(effects[key]),v['pairs']) for key,v in counts.items()]
    save('Counts.csv','cut stage routes ids pairs',stages)
    print(*stages,sep='\n')
    print('Original parent partition',Counter(proofs.values()),'remaining 0')


if __name__=='__main__':
    audit()
