"""Retain exact X pairs at each transport before projecting any marginal."""
from Integrate import *
from functools import cache
import Signed as S

@cache
def relation(x,y,s):
    return tuple((v,y&(s>>v)) for v in bits(x) if y&(s>>v))

@cache
def combine(matrices):
    rel=defaultdict(int)
    for a in matrices:
        for v,y in relation(*a):rel[v]|=y
    return tuple(sorted(rel.items()))

def capture(base):
    # Observe accepted matrices before Signed.py unions their marginal masks.
    matrices=set()
    fn=S.paired
    def collect(*args):
        l,r,s=ans=fn(*args)
        if s:matrices.add(ans)
        return ans
    S.paired=collect
    try:
        for v in S.rebuild({k:bounds(x) for k,x in base.items()},base,S.losses(),*S.inputs()):
            rel=combine(tuple(sorted(matrices)))
            assert masks(rel)==v[-3:]
            matrices.clear()
            yield v,rel
    finally:
        S.paired=fn

def masks(rel):
    x=y=s=0
    for v,z in rel:
        x|=1<<v
        y|=z
        s|=z<<v
    return x,y,s

def count(rel,x,y):
    return sum((w&y).bit_count() for v,w in rel if (x>>v)&1)

def main(out):
    base=base_masks()
    d,refs=read_rules(base)
    before,after=fine(out,base,d,refs)
    joint=defaultdict(dict)
    for rid,x,y in rows(A1/'Relations.csv.gz'):
        assert x not in joint[rid]
        joint[rid][x]=y
    delta={r.transport:r for r in rows(A5/'LiveSigned.csv.gz')}
    stats=defaultdict(lambda:[0,set(),0])
    def add(name,p,n):
        for label in ('all','positive' if p.c else 'zero'):
            g=stats[name,label]
            if n:
                g[0]+=1
                g[1].add(p.id)
                g[2]+=n
    def side(k,p):
        H,a,E,D,e,j=k
        m=p.n-(67-H-a)
        q=k+(p.c,m)
        assert m>=0
        s=base[k]
        two=after.get(q,(0,0,0))[1] if H==35 else s
        four=d['A4'].get(k,s)
        five=before.get(q,(0,0))[1] if k in d['contacts'] else d['A5'].get(k,s)
        both=after.get(q,(0,0,0))[2] if H==35 else five
        assert two&five==both
        assert not two&~d['A2'].get(k,s) and not five&~d['A5'].get(k,s)
        assert k not in d['A3'] and (k in d['A1'])==bool(p.pathExcluded)
        assert (k not in d['A1+A4']) or not four
        return two,four,five

    details=[]
    sources=(capture(base),rows(S.V3/'Paired3.csv.gz'),rows(S.V3/'RouteInput.csv.gz'),rows(A1/'Pairs5.csv.gz'))
    for (v,rel),u,r,p in zip(*sources,strict=True):
        assert u==v and p.transport==u.transport==r.transport and p.id==u.id==r.id
        assert all(getattr(r,k)==getattr(p,k) for k in r._fields[:18]+('supportID',))
        assert p.j==1 and not any(p[-7:]) and p.certificate
        assert (p.inputXmask,p.inputReverseXmask,p.inputSumMask)==u[-3:]
        L=p.H,p.a,p.E,p.D,p.e,p.j
        R=p.reverseH,p.a,p.E,p.reverseD,p.e,p.j
        x,y,s=u[-3:]
        assert count(relation(x,y,s),x,y)==p.inputPairs
        # Verify the marginal replay by intersecting the captured conditional rows.
        a,b=d['A5'].get(L,x),d['A5'].get(R,y)
        ch=delta.pop(u.transport,None)
        if ch:assert ch.id==u.id and not any(ch[2:4])
        expect=tuple(m^n for m,n in zip((x,y,s),ch[-3:])) if ch else (x,y,s)
        assert masks((i,j&b) for i,j in rel if (a>>i)&1 and j&b)==expect
        old=dict(rel)
        new=joint[p.jointRelation]
        assert all(not z&~old.get(i,0) for i,z in new.items())
        assert sum(z.bit_count() for z in new.values())==p.jointPairs
        l2,l4,l5=side(L,p)
        r2,r4,r5=side(R,p)
        n=count(rel,x,y)
        n2=count(rel,l2,r2)
        n4=count(rel,l4,r4)
        n5=count(rel,l5,r5)
        n24=count(rel,l2&l4,r2&r4)
        left,right=l2&l4&l5,r2&r4&r5
        ext=count(rel,left,right)
        nj=count(new.items(),left,right)
        path=p.e0<=18 and 64*p.a>102*p.e0
        cert='PathRank' if path else 'Surplus'
        if not path:assert p.certificate=='Surplus.md'
        assert 0<=nj<=ext<=min(n2,n4,n5)<=n<=p.inputPairs
        for label,num in [('input_outer',p.inputPairs),('input',n),('A2',n2),('A3',n),
                          ('A4',n4),('A5',n5),('A2_A3_A4',n24),('external',ext),
                          ('A1_joint',p.jointPairs),('external_joint',nj),
                          ('external_joint_path',0 if path else nj),('A1_path',0 if path else n),
                          ('A1',0),('all',0)]:
            add(label,p,num)
        details.append((p.transport,p.id,p.supportID,p.c,p.n,*L,p.reverseH,p.reverseD,n,n2,n4,n5,n24,ext,nj,cert,0))
    assert not delta and len(details)==53860
    assert stats['input','all'][0]==53860 and stats['A4','all'][0]==50720
    assert stats['A1_path','all'][0]==18194 and len(stats['A1_path','all'][1])==22
    write(out,'Routes.csv.gz','transport id supportID c n '+KEY+
          ' reverseH reverseD inputPairs A2Pairs A4Pairs A5Pairs A234Pairs externalPairs jointExternalPairs parentProof retainedPairs',details)
    write(out,'Signed.csv','stage cut routes ids pairs originalIDs',
          ((s,c,n,len(ids),num,'|'.join(map(str,sorted(ids)))) for (s,c),(n,ids,num) in stats.items()))
    expected={'input':(53860,92,58318087),'external':(50720,80,50114977),
              'external_joint':(50720,80,44020085),'all':(0,0,0)}
    def measures(stage):
        n,ids,t=stats[stage,'all']
        return n,len(ids),t
    assert all(measures(g)==v for g,v in expected.items())
    # No complementary route or ID exhaustion in this order.
    for g in ('A2','A3','A5'):
        assert measures(g)[:2]==measures('input')[:2]
    for g in ('A2_A3_A4','external'):
        assert measures(g)[:2]==measures('A4')[:2]
    def drop(a,b):
        return tuple(x-y for x,y in zip(measures(a),measures(b)))
    effects=[]
    prev='input'
    for g,end in [('A2','A2'),('A3','A2'),('A4','A2_A3_A4'),('A5','external'),('A1','all')]:
        alone=drop('input',g)
        addloss=drop(prev,end)
        shared=tuple(x-y for x,y in zip(alone,addloss))
        effects.append((g,*alone,*addloss,*drop('input',end),*shared))
        prev=end
    cols=' '.join(p+'_'+s for p in ('alone','increment','cumulative','overlap') for s in ('routes','ids','pairs'))
    write(out,'SignedEffects.csv','agent '+cols,effects)
    for (s,c),(n,ids,num) in stats.items():
        if c=='all':print(s,n,len(ids),num)

if __name__=='__main__':
    main(Path(sys.argv[1]))
