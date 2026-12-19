"""Price a three-vertex inactive set at original H=33. See Three.md."""
import csv
import json
import sys
from collections import Counter
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "transition"))
from Layer import roots, reprice, compute
from Normal import standard, read

def restore(rows):
    starts = {}
    for v,z,c in rows:
        if v[0] == 'vertex':
            s = v[-1]
            if v[:-1] in starts:
                l,d = starts[v[:-1]]
                assert l < s
                for m in range(l+1, s):
                    coeff = {k: (s-m)*d.get(k,0)+(m-l)*c.get(k,0) for k in d.keys() | c.keys()}
                    assert all(x%(s-l)==0 for x in coeff.values())
                    yield v[:-1]+(m,),z,Counter({k:x//(s-l) for k,x in coeff.items()})
            starts[v[:-1]]=s,c.copy()
        yield v,z,c

def strengthen(M,tri,a=31,e=22,cap=4):
    assert a == 31 and (e,cap) in {(20,4),(22,4),(18,6)}
    reprice(M,M.cols,0,0)
    old,M.cols = M.cols,[]
    M.rhs['plain']=M.target
    M.rhs['ichord']=6 if tri else -4
    M.rhs['cutmax']=-cap
    for v,z,c in restore(old):
        c['plain']=z
        if v[0]=='vertex':
            _,d,b,t,k,f,r,j,s=v
            h=d-b
            if (h-j+13-d if f else j)>cap: continue
            if f:
                c["cutmax"]=j-h
            if not f and b<6:
                c['ichord']=s if tri else -s
                if tri and s!=2: continue
            elif tri and (b-t-r + s > 2 or (b-t-r)*(1+s)>1):continue
            if b>=6:
                q=h-j
                if q==s:
                    if q==3 and tri:continue
                    if q==1:z-=102
                    if q==2:z-=102 if tri else 204
                    if q==3:z-=306
                elif h==3 and j==0 and s==2:
                    z-=51 if tri else 102
                if tri and j and s and q<=3:
                    z+=51*(q-s)
        if v[0]=='cut':
            if v[3]-v[2]>cap:continue
            z+=348 if tri else 464
        M.add(v,z,c)
    M.keys=sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=str)
    M.eq.intersection_update(M.keys)
    return M


def local():
    # A lone page. C is the set of copies containing the chord yu.
    for missing in range(3):
        options=[i for i in range(3) if i!=missing]
        for C in range(1,8):
            costs=[]
            for i in options:
                count=0
                for m in range(3):
                    uv=int(m!=i)
                    yu=C>>m&1
                    xu=int(m==i)
                    xy=int(not (xu or yu))
                    assert uv+xu==1 and 1<=xy+yu+xu<=2
                    count+=xu+xy
                costs.append(count)
            assert max(costs)<=3 and sum(costs)<=5
    # Two adjacent postponed pages on distinct chords.
    for a in range(3):
        for b in range(3):
            if a==b:continue
            for i in range(3):
                xu,yu,xy=int(i==a),int(i==b),int(i not in (a,b))
                assert xu+yu+xy==1
                assert xu+int(i!=a)==yu+int(i!=b)==1


def replay():
    import io
    local()
    caps={(int(r['a']),int(r['e']),int(r['D'])):int(r['W_cap']) for r in read('Layer')}
    ids={(31,int(r['e0']),int(r['D0'])):int(r['id']) for r in read('Original5')
         if r['a']=='31' and r['outcome']=='open' and (r['e0'] in ('20','22') or (r['e0']=='18' and r['D0'] in ('24','25')))}
    assert set(ids.values())=={389,390}|set(range(394,402))|set(range(403,408))
    assert max(caps[k] for k in ids)<=1370
    scores={k:{} for k in ids}
    prices=json.loads((HERE/'Three.json').read_text())
    legacy=json.loads((HERE.parent/'transition'/'Normal.json').read_text())
    M=standard(roots(0,1370,31,31,16,22))
    base=M.cols
    for t in (2,3,4):
        reprice(M,base,0,t)
        use=legacy[f'st0_26_31_1380_{t}']
        keys=set(map(str,M.keys))
        vals=compute(M,{k:v for k,v in use.items() if k in keys})
        for k in ids:
            scores[k]['lambda'+str(t)]=vals[k]
    reprice(M,base,0,2)
    # D=e forces no marked crossings and saturation at every active vertex.
    M.cols=[(v,z,c) for v,z,c in M.cols if v[0]!='vertex' or
            (v[1]==13 and v[1]-v[2]==v[7] if v[5] else v[7]==0)]
    key=31,20,20
    scores[key]['lambda2']=compute(M,prices['lambda2'])[key]
    del M,base
    assert all(max(row.values())<0 for k,row in scores.items() if k!=(31,18,24))
    # All higher-debt triples pass through the original threshold-zero test.
    M=standard(roots(0,1362,31,31,16,22))
    reprice(M,M.cols,0,0)
    vals=compute(M,prices['plain'])
    for k in ids:
        if k[1]<=20 and k[2]>=25:
            assert caps[k]<=1362
            scores[k]['triangle']=scores[k]['other']=vals[k]
    del M

    import copy
    from Simultaneous import augment
    simultaneous=json.loads((HERE/'Simultaneous.json').read_text())
    for e,U in [(22,1364),(20,1370)]:
        source=standard(roots(0,U,31,31,16,22))
        for tri,label in [(1,'triangle'),(0,'other')]:
            # The score changes in place, so give each branch fresh columns.
            M=copy.copy(source)
            M.eq=source.eq.copy()
            M.rhs=source.rhs.copy()
            M.cols=[(v,z,c.copy()) for v,z,c in source.cols]
            M=strengthen(M,tri,e=e,cap=4)
            if e==20:
                augment(M,tri,e=e,cap=4)
                p=simultaneous[f'{tri}_{U}_4']
            else:
                p=prices[label]
            vals=compute(M,p)
            for k in ids:
                if k[1]==e and k[2]-e<=4:
                    assert caps[k]<=U
                    scores[k][label]=vals[k]
            print(e,label,len(M.cols),flush=True)
            del M
        del source
    from Cycle import bipartite, cycle
    special=json.loads((HERE/'Cycle.json').read_text())
    k=31,18,24
    assert caps[k]<=1364
    source=standard(roots(0,1364,31,31,16,22))
    for tri,label in [(2,'lambda2'),(3,'cycle'),(1,'triangle'),(0,'other')]:
        M=copy.copy(source)
        M.eq=source.eq.copy()
        M.rhs=source.rhs.copy()
        M.cols=[(v,z,c.copy()) for v,z,c in source.cols]
        if label=='lambda2':
            reprice(M,M.cols,0,2)
        elif label=='cycle':
            cycle(M)
        else:
            strengthen(M,tri,e=18,cap=6)
            bipartite(M,tri)
        val=compute(M,special[label])[k]
        print(k,label,val,flush=True)
        if label=='cycle':
            cycle_value=val
        elif label=='lambda2':
            scores[k][label]=val
        else:
            scores[k][label]=max(cycle_value,val)
        del M
    data=io.StringIO()
    writer=csv.writer(data,lineterminator='\n')
    fields=['lambda2','lambda3','lambda4','triangle','other']
    writer.writerow(['id','a','e0','D0',*fields,'outcome'])
    for k in sorted(ids):
        row=scores[k]
        assert set(row)==set(fields)
        assert max(row.values())<0
        outcome='excluded'
        writer.writerow([ids[k],*k,*(row.get(t,'') for t in fields),outcome])
    print(data.getvalue(),end='')
    path=HERE/'Three.csv'
    if '--write' in sys.argv:
        path.write_text(data.getvalue())
    assert path.read_text()==data.getvalue()


if __name__=='__main__':
    replay()
