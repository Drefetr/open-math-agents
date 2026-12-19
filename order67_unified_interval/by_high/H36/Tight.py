"""Additional pure-root inequalities on a smaller domain."""
from Incidence import basis
from Terminal import tangent,unit
from Roots import bill
def sharpen(a,m,j,hit,U,B,WC):
    rows,labels,s,rhs=basis(a,m,j,hit,U,B)
    eq=set(labels[:s])
    n=31+m
    r=31-a
    for tag,d in rows:
        kind=tag[0]
        if ('flow',tag) in d and d['flow',tag]<0:continue
        if kind=='Y':
            _,b,p=tag
            t=b-p
            users=p*(27-2*b+p)//2
            d['diam',b,p]=users-(n-p)
            if b==12 and p<3:d['few',b,p]=0
            if b!=12:
                z=min({13:0,11:8,10:17}.get(b,n),users)
                d['pin',b,p]=2*z+(14-b)*t-2*(n-p)
                d['clip3',b,p]=2*(2*z+(14-b)*t)
            d['inc']=d.get('rank',0)+min(users,{13:0,12:3,11:8,10:17}.get(b,n-p))
            limit=0 if p>=r+m+hit else 1 if p>r+m or hit<=2 else 2
            for beta in (0,75,120,175,250):
                low=bill(n,b,p,beta,limit)
                if hit==1 and p==0:
                    wa=18*a-2*(29 if a==30 else 30)+20
                    low=4*tangent(65-b,n-1,beta)+32*beta+2*unit*wa//a
                delta=max(0,bill(n,b,p,beta,0)-low)
                d['root',b,p,beta]=unit*U+2*beta*WC-low+(hit-1)*(delta//max(1,p-hit+1))
        if kind=='full':
            _,b,p,z,i=tag
            if p<3 and z==3 or p==0 and z:d['few',b,p]=-1
        if kind=='C':
            _,b,p,K,u,h,R=tag
            limit=0 if p>=r+m+hit else 1 if p>r+m or hit<=2 else 2
            for beta in (0,75,120,175,250):
                diff=bill(n,b,p,beta,0)-bill(n,b,p,beta,limit)
                d['root',b,p,beta]=-2*unit*(2*u+h)-4*beta*(u+h+R)
                if K=='A':d['root',b,p,beta]-=diff//max(1,p-hit+1)
        if kind=='edge':
            _,b,p,z,q=tag
            for i,h,k,l in ((b,p,z,q),(z,q,b,p)):
                d['diam',i,h]=d.get(('diam',i,h),0)+l
                for beta in (0,75,120,175,250):
                    key='root',i,h,beta
                    d[key]=d.get(key,0)-4*unit*k-4*beta*l
                    if hit==1 and h==0:d[key]+=-(-4*unit*l//a)
    labels=sorted(eq,key=str)+sorted(set(rhs).union(*(set(d) for _,d in rows))-eq-{'width'},key=str)
    return rows,labels,len(eq),rhs
