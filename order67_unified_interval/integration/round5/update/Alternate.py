"""Cross-check every fine query by installing a supplied Mix in the historical cache."""
from Integrate import *
from tempfile import TemporaryDirectory
from subprocess import run
import Wide
sys.path.insert(0,str(A5))
import Family, Single

def mixed(t):
    H,a,E,D,e,j,c,u,m,S,f,g,h,ai,am,ii,im,mm=t
    r=67-H-a
    n=r+m
    T=5*f+6*g+7*h
    assert f+g+h==m and ai+am==c==D-e-u and S==ai+2*ii+im and T==am+2*mm+im
    assert min(t[6:])>=0 and 5*r<=S<=13*r
    if (c==0)!=(n==0) or 1<=c<=4 or 5<=c<=8 and n!=1 or c<=11 and n>2:
        return None
    if c==9 and n==2 and (S+T!=11 or h or g>1):return None
    if 3*(ii+mm+im)>n*n or 3*ii>r*r or 3*mm>m*m or im>r*m:return None
    loss=max(5*f-c-g-2*h,0)
    small=8*(5*f+4*g+h)-10*c
    if S<5*r+loss:return None
    for rem in (0,loss):
        z=S-rem
        if small-8*rem>min(10*z,14*z-44*r,28*z-184*r+4*((13*r-z)//8)):return None
    l=am+im
    cost=5*f+4*g+3*h
    if cost+10*((max(0,8*r-S)+2)//3)>c+S:return None
    if m and (l<max(cost,3*m+2,[0,5,9,12,15][min(m,4)]) or l==cost and not f and g<3):return None
    surcharge=min((8*p+5*q for p in range(5*f+1) for q in range(6*g+1)
                   if 0<=l-p-q<=7*h),default=10**6)
    if 32*(5*f+4*g+h)+surcharge>40*l:return None
    z=S-8*r
    t0=max(0,(small-24*r-21*z+13*loss+22)//23)
    if t0>5*r:return None
    return f,g,h,z,3*f+2*g+h+z,76*f+52*g+26*h+29*z,ai,ii,im,mm,t0

def contacts(t,X):
    H,a,E,D,e,j,c,u,m=t[:9]
    if j>1 and (E<=22 or a==26 and E==24):return False
    r=67-H-a
    if D-e>11 or r>2:return True
    assert (c,m) in options(r,D-e)
    if any(Family.margin((H,a,E,D,e,X,c,m),p)>0 for p in prices):return False
    if not r and m<=1 and (E<=22 or a==26 and E==24):
        return min(Single.margin(a,e,u,X,c,b) for b in (range(6,14-c) if c else [0]))<=0
    if (a,E,r,c)==(27,24,0,0):
        return Single.margin(a,e,u,X,partial=True)<=0
    return True

def options(r,gap):
    if not r:yield 0,0
    for c in range(5,gap+1):
        if r==1 or r==0 and c<=7:yield c,1-r
        if c>=9:yield c,2-r

prices=Family.prices()

def alternate(out,tmp):
    cache=gzip.decompress((B/'Wide.dat.gz').read_bytes())
    for n,v in zip(Wide.PARTS,cache.split(b'\0'),strict=True):
        (tmp/n).write_bytes(v)
    (tmp/'empty').touch()
    raw=(Wide.BASE/'Fibre.cpp').read_text()
    src=Wide.prefix()+'    map<array<int,6>,Row> all;\n'+raw[raw.index('    Row l;\n    while(input>>l.H)'):raw.index('        if(l.H!=last)')]+r'''
        all[{l.H,l.a,l.E,l.D,l.e,l.j}]=l;
    }
    assert(input.eof());
    array<int,6> key;
    int u, use;
    string mask;
    while(cin>>key[0]){
        for(int j=1;j<6;j++)cin>>key[j];
        l=all.at(key);
        cin>>u>>fixedM>>use;
        memo.clear();
        mixed.clear();
        if(use){
            Mix v;
            cin>>v.f>>v.g>>v.h>>v.z>>v.w>>v.q>>v.ai>>v.ii>>v.hi>>v.hh>>v.tmin;
            mixed[{67-l.a-l.H,l.D-l.e-u,fixedM}]={v};
        }
        cin>>mask;
        assert(cin);
        l.um&=1LL<<u;
        for(int i=0;i<int(mask.size());i++){
            int x=int(mask.size())-1-i;
            Answer result{};
            out<<int(mask[i]=='1' && search(l,result,x));
        }
        out<<'\n';
    }
    assert(cin.eof() && out);
}
'''
    (tmp/'verify.cpp').write_text(src)
    run(['g++','-std=c++17','-O3',tmp/'verify.cpp','-o',tmp/'verify'],check=True)
    live={}
    with (out/'Full.csv').open() as f:
        r=csv.reader(f)
        next(r)
        for row in r:
            *t,x=map(int,row)
            assert tuple(t) not in live
            live[tuple(t)]=x
    base=base_masks()
    for k,x in base.items():
        H,a,E,D,e,j=k
        if a>=26 and D-e<=11 and 67-H-a<=2:
            for c,m in options(67-H-a,D-e):
                live[k+(c,D-e-c,m)+(-1,)*9]=x
    ask=[]
    with (tmp/'in').open('w') as f:
        for t,x in live.items():
            m=mixed(t) if t[9]>=0 else ()
            if m is None:continue
            print(*t[:6],t[7],t[8],int(bool(m)),*m,format(x,'b'),file=f)
            ask.append(t)
    with (tmp/'in').open() as f:
        run([tmp/n for n in ('verify','newrules','prices','next','out','trueE','empty',
                   'unused','rates','partner.lines','prices.hall','empty','pts')],stdin=f,check=True)
    with (tmp/'out').open() as f:
        wide={t:int(v,2) for t,v in zip(ask,f,strict=True)}
    targets=defaultdict(int)
    with gzip.open(out/'Refinements.csv.gz','rt') as f:
        r=csv.reader(f)
        next(r)
        for row in r:
            *fields,x,y,z=map(int,row)
            t=tuple(fields)
            assert x==live.pop(t) and y==wide.get(t,0)
            assert z==sum(1<<b for b in bits(y) if contacts(t,b))
            if (t[0]==35)==(t[9]>=0):
                targets[t[:6]]|=z
    assert not live
    current=index(out/'Reduced.csv.gz',KEY,'Xmask')
    lost=0
    for r in rows(out/'Decisions.csv.gz'):
        k=r[:6]
        y=r.coarse_Xmask & targets.get(k,base[k])
        assert y==current.get(k,0)==r.retained_Xmask
        lost+=(r.coarse_Xmask-y).bit_count()
    assert lost==573
    print('Validated all fine queries, including',lost,'extra lost bits')

if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()
    with TemporaryDirectory(dir=out) as temp:
        alternate(out,Path(temp))
