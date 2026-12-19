"""Integer replay of H35. Run python3 -B Check.py [--write]."""
from collections import Counter,defaultdict
from hashlib import sha256
import csv,gzip,io,json,subprocess,sys
from Dual import verify,upper,SCALE
from Model import ROOT,HERE,BASE,inputs,system,bound,hit
import Eleven,Inactive

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

KEY="H,a,E,D,e,j"
HEADER=KEY+",Xmask,Xmin,Xmax,near"
PLACE=KEY+",c,u,m,S,m5,m6,m7,AI,AM,II,IM,MM"

def export(name,header,rows):
    f=io.StringIO()
    w=csv.writer(f,lineterminator='\n')
    w.writerow(header.split(','))
    w.writerows(rows)
    data=f.getvalue().encode()
    if name.endswith('.gz'):
        data=gzip.compress(data,mtime=0)
        read=lambda p:gzip.decompress(p.read_bytes())
        expected=gzip.decompress(data)
    else:
        read=lambda p:p.read_bytes()
        expected=data
    path=HERE/name
    if sys.argv[1:]==['--write']:
        path.write_bytes(data)
    assert read(path)==expected,name

def counts(rows):
    return (len({r[:4] for r in rows}),len({r[:3] for r in rows}),
            len(rows),sum(r[6].bit_count() for r in rows))

def fields(mask):
    assert mask>0
    return mask,(mask&-mask).bit_length()-1,mask.bit_length()-1,(mask>>67)&16383

def check_inputs():
    for line in (HERE/'Inputs.sha256').read_text().splitlines():
        digest,name=line.split()
        assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    r17=ROOT/'critical_transfer/round17'
    if (r17/'After.csv.gz').exists():
        for command in ['Impact.py','Frontier.py']:
            subprocess.run([sys.executable,'-B',command],cwd=r17,check=True)
    else:
        print('Round 17 unavailable. Using the identical H=35 Round 5 slice.')
    records,cases=inputs()
    assert len({r[:6] for r in records})==len(records)
    assert all(fields(r[6])==r[6:] for r in records)
    assert counts(records)==(173,21,579,3140)
    assert len(set(cases))==6167 and len({t[:18]for t in cases})==1491
    # Read the fine masks in the other direction, by key, without bit scanning.
    orig={r[:6]:r[6]for r in records}
    dec=defaultdict(int)
    for t in cases:
        dec[t[:18]]+=1<<t[-1]
        H,a,E,D,e,j,c,u,m,S,f,g,h,ai,am,ii,im,mm,x=t
        assert H==35 and 30<=a<=32 and E<=e<=D and c+u+e==D
        assert m==f+g+h and 0<=m<=1 and S==ai+2*ii+im and c==ai+am
        assert 5*f+6*g+7*h==am+2*mm+im and mm==0
    with gzip.open(BASE/'Refinements.csv.gz','rt')as f:
        assert next(f).strip()==PLACE+',input_Xmask,fixed_Xmask,retained_Xmask'
        seen=set()
        for row in csv.reader(f):
            if row[0]!='35':continue
            t=tuple(map(int,row))
            mask=t[-1]&orig.get(t[:6],0)
            if not mask or t[9]<0:continue
            assert t[9]>=0 and t[:18] not in seen and dec[t[:18]]==mask
            seen.add(t[:18])
        assert seen==set(dec)
    for a in (30,31,32):
        R=[r for r in records if r[1]==a]
        print('a',a,counts(R),'j',sorted(Counter(r[5]for r in R).items()))
    return records,cases

def transpose(model,sparse):
    # Independent of Dual.verify: form a weighted sum by constraint, then
    # check every resulting entry and recompute the affine right side.
    rows,rhs,labels,s=model
    byrow=defaultdict(list)
    labels_set=set(labels)
    for j,(_,col) in enumerate(rows):
        for k,x in col.items():
            assert type(x)==int and (k in labels_set or k=='width')
            byrow[k].append((j,x))
    need=[0]*len(rows)
    for j,w in byrow['B']:need[j]-=w*10**11
    affine=Counter()
    for i,y in sparse:
        assert 0<=i<len(labels) and (i<s or y<=0)
        k=labels[i]
        affine[k]=y
        for j,x in byrow[k]:
            need[j]-=x*y
    offset=13000*max(0,max(need))+sum(affine[k]*rhs[k] for k in rhs)
    return offset,{k:affine[k]for k in ('S','T','x','D','e','u')}

def prices():
    assert SCALE==10**11
    data=json.loads(gzip.decompress((HERE/'Prices.json.gz').read_bytes()))
    result=[]
    assert len(data)==18
    for i,(arg,terms) in enumerate(data,1):
        assert len(arg)==6 and all(type(x)==int for x in arg)
        a,m,E,W,V,B=arg
        assert m in (0,1) and 0<=B<=84
        model=system(*arg)
        labels=model[2]
        assert len(set(labels))==len(labels)
        assert terms==sorted(terms) and len(dict(terms))==len(terms)
        sparse=dict(terms)
        vector=[sparse.get(j,0) for j in range(len(labels))]
        cert=verify(model,vector)
        assert cert==transpose(model,terms)
        name='P%02d'%i
        print(name,arg,'hit',hit(a,E),'columns',len(model[0]),flush=True)
        result.append((name,arg,cert))
    return result

def classify(t,certs):
    _,a,E,_,_,_,_,_,m,*_=t
    if a==32 and E<=20:
        assert hit(32,26)==1
        return 'Path32'
    d=bound(t)
    if a==30:i=1+m
    elif a==31:i=5 if E==34 else 3+m
    elif m:i=7 if E==34 else 6
    elif E>=28:i=next(j for j in range(8,13) if E<=certs[j-1][1][2])
    elif t[4]>=24:i=13
    else:i=next(j for j in range(14,19) if d['W']<=certs[j-1][1][3])
    name,(a0,m0,cap,W,V,b),cert=certs[i-1]
    assert (a,m)==(a0,m0) and E<=cap and d['W']<=W and d['WC']<=V and b==84
    k=upper(cert,t)
    return name+'='+str(k) if k<0 else 'open'

def partition(records,cases,certs):
    raw=defaultdict(int)
    retained=defaultdict(int)
    details=defaultdict(int)
    used=Counter()
    for t in cases:
        k=t[:6]
        chain=classify(t,certs)
        v=1<<t[-1]
        assert not details[t[:-1],chain]&v
        details[t[:-1],chain]|=v
        raw[k]|=v
        if chain=='open':retained[k]|=v
        for entry in chain.split():used[entry.split('=')[0]]+=1
    assert raw=={r[:6]:r[6] for r in records}
    assert set(used).issuperset(name for name,_,_ in certs)
    # Independent intersection: a bit is removed only on unanimous rejection.
    possible=defaultdict(set)
    audit=defaultdict(int)
    for (pr,chain),v in details.items():
        assert v and not audit[pr]&v
        audit[pr]|=v
        possible[pr[:6]].update(x for x in range(141) if v>>x&1 and chain=='open')
    assert sum(m.bit_count()for m in audit.values())==len(cases)
    removed=[]
    residual=[]
    groups=Counter()
    for row in records:
        k=row[:6]
        m=retained[k]
        assert m==sum(1<<x for x in possible[k])
        loss=row[6]&~m
        assert not loss&m and m|loss==row[6]
        _,a,E,D,e,j=k
        if m:
            residual.append((*k,*fields(m)))
            groups[a,4*a+E//2,4*a+e//2,j]+=1
        if loss:
            tag='Path32' if a==32 and E<=20 else 'AllPlacements'
            removed.append((*k,loss,tag))
    print('Price uses by placement/X',sorted(used.items()))
    print('Input',counts(records),'residual',counts(residual),'removed',counts(removed))
    print('Surviving (a,U,I,j) groups',sorted(groups.items()))
    assert counts(residual)==(0,0,0,0) and counts(removed)==counts(records)
    export('Residual.csv',HEADER,residual)
    export('Removed.csv',KEY+',removed_Xmask,certificate',removed)
    export('Ledger.csv.gz',PLACE+',Xmask,chain',
           [(*pr,v,c) for (pr,c),v in sorted(details.items())])

if __name__=='__main__':
    assert sys.argv[1:] in ([],['--write'])
    records,cases=check_inputs()
    subprocess.run([sys.executable,"-B",str(ROOT/"simultaneous_selection/round5/Residual.py")],check=True)
    Inactive.check()
    Eleven.check()
    subprocess.run([sys.executable,'-B',str(HERE/'Path.py')],check=True)
    partition(records,cases,prices())
