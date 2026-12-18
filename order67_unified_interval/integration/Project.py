"""Integer replay of the prices on common profiles. Emit inequalities for Fibre.cpp."""
import sys,json,gzip
from Matrix import *
from family import prices_by_count, AMBIENT, YMIN
from verify import load_data

def make(a,certs):
    eq,rhs,cols=base(a)
    rows=defaultdict(list)
    part=[]
    for i,(tag,r,_) in enumerate(cols):
        part.append(tag[0] if tag[0] in ('v','g') else 'aux')
        for k,x in r.items():
            assert type(x) is int
            if x: rows[k].append((i,x))
    n=len(cols)
    j=part.index('g')
    l=part.index('aux')
    assert part==['v']*j+['g']*(l-j)+['aux']*(n-l)
    output=[]
    for y in certs:
        score=[0]*n
        lim=a-23
        for k,v in y.items():
            assert k in rows and type(v) is int and (v>=0 or k in eq),k
            if k.startswith('del') and k!='delete':
                lim=min(lim,int(k[3:]))
            for i,u in rows[k]:score[i]+=u*v
        M=67*(max(score[:j])+max(score[j:l]))+50000*max(0,max(score[l:]))
        def value(b):
            return sum(v*y.get(k,0) for k,v in b.items())-M
        for E in range(20 if a==24 else 2*(a//4+1),25 if a==24 else 53,2):
            if delete_count(a,E)>lim:continue
            z=dict.fromkeys('D e H Q W p B C N x'.split(),0)
            z.update(a=a,E=E,nmask=1,K0=0,debt=1,slack=1)
            p=parameters(z,{(a,E,0):0})
            p.update(boundary=0)
            w=lambda k:y.get(k,0)
            row=(value({**rhs,**p}),w('high'),w('stateD'),w('induced'),-w('width'),
                 w('W'),w('Q'),w('K'),w('boundary'),w('slack'),w('debt'),
                 w('X')-w('demand'),w('P'),w('B'),w('C'),-w('N'))
            assert all(abs(v)<10**18 for v in row)
            output.append((a,E,*row))
    return output

def project(pricefile,out):
    d=json.loads(gzip.decompress(Path(pricefile).read_bytes()))
    assert sorted(map(int,d))==list(range(24,35))
    with open(out,'w') as f:
        for a in range(24,35):
            rows=sorted(set(make(a,d[str(a)])))
            print(a,len(d[str(a)]),'verified,',len(rows),'specialisations',flush=True)
            for row in rows:print(*row,file=f)

def boxes(source,table,out):
    loss={(a,E,D):x for a,E,D,x in load_data(Path(table).read_bytes())}
    cache={}
    with open(out,'w') as f:
        for z in data(source):
            H,a,E,e,D=(z[k] for k in ('H','a','E','e','D'))
            r=67-H-a
            t,u=first(z['debt']),first(z['slack'])
            aa=min(AMBIENT[a-24]-e,5*a-e-u-z['K0'])
            internal=min(5*(67-H)-D-t,aa+2*(5*r-t))
            key=H,a,E,D+t,internal,t
            if key not in cache:
                data0=prices_by_count(*key)
                cache[key]=len(cache)
                print(0,cache[key],len(data0),*(i for v in data0 for i in v),file=f)
            assert z['debt']<2**61 and z['slack']<2**61
            c=caps[H,a]
            print(*z.values(),cache[key],loss[a,E,D],delete_count(a,E),YMIN[H-33],
                c['mixed_max'],c['c_max'],c['AA_max'],c['extraAA_max'],file=f)
    print('Family slices',len(cache))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    if len(sys.argv)==3: project(*sys.argv[1:])
    else: boxes(*sys.argv[1:])
