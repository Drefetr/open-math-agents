"""Integer coefficients for the active contact and deletion bounds."""
from functools import lru_cache
from pathlib import Path
from deletion_rows import exact
from PureClipping import capacity,PRICES

THETA = (0,)*10+(6,16,30,44)
ZERO = {10:17,11:8,12:3,13:0}
CAP = {10:7,11:6,12:5,13:4}
BASE = Path(__file__).resolve().parent

@lru_cache(None)
def strong(d,b):
    terms = []
    z = 0
    for j in range(1, 15-d):
        z += j+1
        z -= j*z%2
        terms.append(2*(15+(j!=1))*(14-d-j)+2*b*j+(d-b)*z)
    return max(0,4*(66-d)-max(terms))

def floor(d,b,p):
    if b==10: return 122+2*(p>=6)
    if b==11: return 146
    if b==12: return 164
    return strong(d,b)

def budget(a,b,p):
    if b<10: return 2*a
    return min(2*(66-b)-floor(b,b,p)//2-(b==12)-(b==11 and p>=5)
               -(b==10 and 4<=p<=5),a-p+ZERO[b])

def margin(a,b,p):
    if b<10: return 2*a
    return min(budget(a,b,p),capacity(a,b,p))

def profiles(a):
    for d in range(6,14):
        for b in range(d+1):
            h=d-b
            if 0<h<5: continue
            for k in (0,*range(8,h+1)):
                for p in range(min(b,CAP.get(b,b))+1):
                    if not h and strong(d,b)>24*b-16*p: continue
                    for q in range(k,h+1):
                        if a==24 and k and p+q>10: continue
                        # t_10,...,t_13 lie in a simplex. Use the extreme points.
                        for target in ([0,10,11,12,13] if b>p else [0]):
                            yield d,b,k,p,q,target

@lru_cache(None)
def peel(h,k,g):
    r={'g'+str((h,k)):-1,'peel':h-g-5*(g==5)}
    for m in range(7,14):
        for c in sorted({3,5,2*m-9,2*m-11,2*m-13}):
            if c<1: continue
            if g in (0,5): v=0
            elif k or g>m: v=c*(g-k)
            else:
                T=(g-1)**2//4+1
                v=2*T-3*g+max(2*min(j*(g-3),2*T-g+j)-(3+c)*j
                                for j in range(g+1))
                if (g,c)==(7,3): v=1
            r[f'link{m}.{c}']=v
    r['peelProjection']=9*(g-k)*(g>=8)-7*{6:4,7:1}.get(g,0)
    return r

def ranks(h,k,q):
    A=int(k>0)
    c=h-q if A else q
    return {'g'+str((h,k)):1,'five':h-k-5*(h>0 and not A)-5*(h==5),
            'star':(c if c>=2 else 0)-c*A,
            'small':5*(h-k)*(h>=8)-{5:5,6:4,7:1}.get(h,0)}

def vertex(a,d,b,k,p,q,target):
    t=(b-p) if target else 0
    h=d-b
    w=d+b
    A=int(k>0)
    O=1-A
    S=int(b>=10)
    H=int(b>=6)
    I=O-H
    c=h-q if A else q
    L=floor(d,b,p)
    e=A*(q-8)
    E=A*(k-8)
    D=A*(5-b)
    i=A*(q-k)
    o=O*(h-q)
    aa=2*p*(p-1+q)+q*(q-1)-3*k
    ao=2*(p+q)*(b-p)+q*(h-q)
    oa=2*(b-p+h-q)*p+(h-q)*q
    oo=2*(b-p+h-q)*(b-p)-2*(b-p)+(h-q)*(h-q-1)
    capAA=4*A*(a-1-p-q)
    capAO=4*O*(a-p-q)
    capOO=4*O*(66-a-b+p-h+q)
    bare=2*p*(b-9)
    local=A*(6-11*E-16*b-(w-4)*k-20*(h-k)+strong(d,b))
    assert local>=0
    rc=2*S*max(0,8*p-budget(a,b,p))
    mc=2*S*max(0,8*p-margin(a,b,p))-2*A*p*t
    r=dict(n=1,high=H,active=A,spokes=p-A*b,marked=q-A*h,
           large=t-S*b,largeA=A*t-S*p,stateE=E,stateD=D,
           width=29*w-(THETA[(w-q)//2]+THETA[(w-q+1)//2])//2,
           density=2*E,AArows=-i,AOrows=-c*A,OOrows=-o,
           AAOrows=-i-2*c*A,AOOrows=-o-2*c*A,extra=-i-2*c*A-o,
           tA=A*(2*((h-1)**2//4+1))-3*k,
           tO=O*(2*((h-1)**2//4+1))*(h>0),
           tCross=2*min(c*max(h-3,0),2*((h-1)**2//4+1)-h+c) if h else 0,
           activeRaw=aa+ao-A*L,activeAA=aa+capAO-A*L,
           activeAO=capAA+ao-A*L,otherRaw=oa+oo-O*L,
           otherOA=oa+capOO-O*L,otherOO=capAO+oo-O*L,
           largeRaw=2*t*(b-1)-S*L,
           largeLow=2*t*p-S*(4*(a-p)-2*budget(a,b,p)),
           largeHigh=2*t*(b-1-p)-S*(L-4*(a-p)),
           clipP=-rc,clipS=-mc,clipQ=2*S*budget(a,b,p)-2*t*q,
           clipT=4*S*(a-p)-2*t*(p+q),
           clipE=2*S*margin(a,b,p)-2*t*(q-A*p),
           clipZero=4*S*ZERO.get(b,0)+2*t*(A*p+O*min(4,p))-2*t*q,
           delete=exact(a,a-23,A,w,p,q))
    # Extra rows price non-R closures and the pure incidence cuts.
    surplus=max(0,bare)
    activeLocal=local+2*(h-k)*A
    assert activeLocal>=E*(E-1)+6*(h-k)*A
    forced=activeLocal+(21-w)*(i+O*q)-min(0,bare)*O
    # Apply the distance-two bound in the marked link at the middle.
    closure = (max(2*k+i,3*h+h%2-(h-1)*c) if A else (1+(h==5))*q)
    angle = activeLocal+(21-w)*(i+O*q)+closure-3*k-2*(i+O*q)
    assert angle >= E+12*i
    r['angles'] = 3*k-closure
    chord = angle-min(0,bare)*O
    r.update(ranks(h,k,q))
    for j,(scale,prices,C,K,R) in enumerate(PRICES):
        r[f'pure{j}']=K*A+C*S-R*E-scale*(forced-E*(E-1))
    G=2*(b-9)*p-2*max(0,8*p-margin(a,b,p),int(b==12 and p==3)) if S else 0
    r['anglePaid']=6*A+G-11*E-chord
    r['paid']=6*A+G-11*E-forced
    r['uniform']=6*A+G-11*E-forced+E*(E-1)
    r['minimumLoss']=6*A-11*E+surplus-r["activeRaw"]-activeLocal-(21-w)*(i+O*q)+E*(E-1)+min(0,bare)
    # Project the incidence rows at vertices of marked degrees five to seven.
    debt = 7*{5:5,6:4,7:1}.get(h,0)
    r['mixedProjection']=9*(H*q+I*(h-q))-debt*H
    r['smallProjection']=9*O*(q if h<=7 else h-q)-debt
    r['boundary']=O*q
    r['component']=O*((67-a)*q-5*(h>0))
    r['light']=k*int(k>=9)-2*int(k==8)
    for z in range(10,14):
        u=t if target==z else 0
        B=int(b==z)
        def add(key,x):
            if x: r[key+str(z)]=x
        add('mass',u-B*b)
        add('reach',u*A-B*p)
        add('raw',2*u*(b-1)-B*L)
        add('toAct',u*p-B*(2*(a-p)-budget(a,b,p)))
        add('fromAct',4*B*(a-p)-2*u*(p+q))
        add('toOther',2*u*(b-1-p)-B*(L-4*(a-p)))
        add('bareDef',2*B*budget(a,b,p)-2*u*q)
        add('singleton',4*B*ZERO[z]+2*u*(min(14-z,p)-q))
        add('singleAct',2*B*(ZERO[z]-(a-p))+u*(min(14-z,p)+p))
        add('subsidy',2*B*margin(a,b,p)-2*u*(q-A*p))
        add('point',-2*B*max(0,8*p-margin(a,b,p))+2*A*p*u)
        add('fixed',-2*B*max(0,8*p-budget(a,b,p)))
        for w2 in range(z+1,14):
            add('sym'+str(w2)+'_',u*(b==w2)-t*(target==w2)*B)

    z13 = t*(target==13)
    r['low13']=4*int(b==13)-(1-H)*z13
    r['demand13']=z13*(b-1)-int(b==13)*(99+(0,0,1,3,3)[p if b==13 else 0])
    r['rankStrict']=A*(0,5,12,19,26,35)[E]
    r['tens']=int(k>=10)
    r['activeAT']=capAA+ao-A*L-2*t*(p+q)+4*S*(a-p)
    r['activeT']=aa+ao-A*L-2*t*(p+q)+4*S*(a-p)
    r['otherTRaw']=oa+oo-O*L-2*t*(b-1)+S*L
    r['otherTA']=oa-2*t*p+capOO-O*L+S*(L-4*(66-a-b+p))
    r['otherTO']=oo-2*t*(b-1-p)+capAO-O*L+S*(L-4*(a-p))
    r['cWeak']=c*(c-1)-2*A*c
    # Maximum ranks of the AAO or AOO rows restricted to crossing columns.
    deficit=int(0<c<5)
    link_cap=(c*c//4 if h!=5 else max(0,c-1)+int(c==5))
    r['needX']=-A*deficit
    r['needY']=-O*deficit
    r['needYZ']=-2*O*deficit-o
    r['needUX']=-2*A*deficit-i
    r['capX']=O*link_cap
    r['capY']=A*link_cap
    r['linkA']=A*(min(q*(h-q),(h-1)**2//4+1-10))
    r['linkO']=O*q*(h-q)
    r['strictRow']=A*(k-8)*(k-9)


    r['angleLift']=S*(2*(b-9)*p-2*(8*p-margin(a,b,p)))-2*A*(q-8)*t+6*A-11*E-chord
    r['lift']=S*(2*(b-9)*p-2*(8*p-margin(a,b,p)))-2*A*(q-8)*t+6*A-11*E-forced
    for key in ('lift','angleLift'):
        r[key] += A*(min(0,bare)+2*p*t)
    if a==24:
        r['inner']=-e-A*p
        r['minTen']=int(k==10)
        r['maxTen']=-int(k==10)
    obj=dict(X=max(0,b-9),P=S,P11=int(b>=11),P12=int(b>=12),
             P13=int(b==13),E=E,e=e,D=D,W=w,
             AA=A*p,AI=I*p,c=O*q,extraAA=i,loss=6*A-11*E+surplus-r["activeRaw"],
             gross=surplus,low=I*p+A*p,
             k8=int(k==8),k9=int(k==9),k10=int(k==10),k10up=int(k>=10),
             rich=S*p,lowPure=int(b>=9),Dextra=D-E,tall=int(k>=11),mixed=H-S-int(6<=b<=9 and not h),
             b8=int(b==8),b9=int(b==9),b10=int(b==10))
    return r,obj

def system(a,states):
    # Every row is >= rhs. Listed equalities have unrestricted prices.
    eq={'n','high','active','spokes','marked','large','largeA','stateE','stateD','choose','peel'}
    rhs=dict(n=67,active=a,choose=1,width=29*1336,density=a+1)
    rhs['uniform']=6
    rhs['rankStrict']=6*a
    if a==24: rhs.update(inner=-26,tens=1)
    rhs['minimumLoss']=6
    rhs['strictRow']=6
    for z in range(10,14):
        eq.update(['mass'+str(z),'reach'+str(z)])
        for w2 in range(z+1,14): eq.add(f'sym{w2}_{z}')
    cols=[]
    types=set()
    for v in profiles(a):
        d,b,k,p,q,t=v
        types.add((d-b,k))
        r,obj=vertex(a,*v)
        cols.append((('v',*v),r,obj))
    for h,k in sorted(types):
        eq.add('g'+str((h,k)))
        for g in ([0] if not h else range(max(5,k),h+1)):
            cols.append((('g',h,k,g),peel(h,k,g),{}))
    # AAA surplus beyond the critical rank minimum, AAO, AOO, OOO.
    aux={
      'U':dict(rankStrict=6*a,AArows=2,AAOrows=2,extra=2,tA=-6,activeRaw=-6,activeAA=-6),
      'X':dict(AArows=2,AOrows=1,AAOrows=2,AOOrows=2,extra=2,tA=-4,tO=-2,
               activeRaw=-4,activeAA=-2,activeAO=-2,otherRaw=-2,otherOA=-2,tCross=-4),
      'Y':dict(OOrows=2,AOrows=1,AAOrows=2,AOOrows=2,extra=2,tA=-2,tO=-4,
               activeRaw=-2,activeAO=-2,otherRaw=-4,otherOA=-2,otherOO=-2,tCross=-4),
      'Z':dict(OOrows=2,AOOrows=2,extra=2,tO=-6,otherRaw=-6,otherOO=-6),
      'clip':dict(activeRaw=-1,activeAO=-1,clipP=1,clipS=1,clipQ=1,clipT=1,clipE=1,clipZero=1)}
    aux['U'].update(needUX=2,strictRow=6)
    aux['X'].update(needX=1,needUX=2,capX=-1,linkA=-2)
    aux['Y'].update(needY=1,needYZ=2,capY=-1,linkO=-2)
    aux['Z'].update(needYZ=2)
    for name in 'UXYZ':
        for k,v in [('activeAT','activeAO'),('activeT','activeRaw'),('otherTRaw','otherRaw'),
                    ('otherTA','otherOA'),('otherTO','otherOO')]:
            aux[name][k]=aux[name].get(v,0)
    for name,t in zip('UXY',(6,4,2)):
        aux[name]['angles']=t
    aux['iso']=dict(angles=1,activeRaw=-1,activeT=-1)
    eq.add('clipSum')
    aux['clip']['clipSum']=1
    for z in range(10,14):
        aux['clip'+str(z)]={'clipSum':-1}
        for key in ('fromAct','bareDef','singleton','subsidy','point','fixed'):
            aux['clip'+str(z)][key+str(z)]=1
    for name,r in aux.items(): r['minimumLoss']=-r.get('activeRaw',0)
    for name,r in aux.items():
        cols.append(((name,),r,{'loss':-r.get('activeRaw',0)}))
    for e,D,L in states:
        rho=int(7*e<6*a or a==24)+int(a==24 and e==26)
        r=dict(choose=1,stateE=-e,stateD=-D,width=L,
               angles=6*rho,activeRaw=-6*rho,activeAA=-6*rho,tA=-6*rho,activeT=-6*rho,
               paid=-6*rho,lift=-6*rho,minimumLoss=6*rho,strictRow=6*rho,rankStrict=6*a*rho)
        if a==24:
            r['minTen']=-1
            r['maxTen']={20:7,22:10,24:12,26:13}[e]
        for j,(scale,_,C,K,R) in enumerate(PRICES):
            r[f'pure{j}']=-scale*6*rho
        cols.append((('s',e,D,L),r,{'loss':6*rho}))
    return eq,rhs,cols

def states(data,a):
    return [(e,D,L) for n,e,D,L in data if n==a and e%2==0 and 2*e>a and
            (a!=24 or 20<=e<=26) and e<=54 and e<=D<=5*a]

def boundary(a,H):
    inactive=67-H-a
    return 0 if inactive==0 else 5 if inactive==1 else 6
