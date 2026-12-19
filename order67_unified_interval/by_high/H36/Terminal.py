"""Classwise comparison inequalities on the same greedy remainder."""
from functools import cache

# simultaneous_selection/round5/Residual.py and active_contacts/deletion_rows.py
T11 = dict(enumerate((93,100,109,119,128,139,149,159,170,180,191,203,
                      216,229,241,255,269,283,299,316), 39))
T12 = dict(enumerate((91,97,104,112,120,128,136,146,157,167,178,190,201,213,
                      225,237,250,261,275,289,303,319,334,350,365,381), 41))
rates = (0,100,200,300,500)
unit = 1000

@cache
def tangent(n,k,beta):
    """Lower bound on unit*(edge count) + beta*(degree sum in C)."""
    if n<52 or beta==0:
        return unit*T12[n]
    f={i:2*(i*i+T11[n-1-i])-n*i for i in range(13) if n-1-i in T11}
    slopes={f[i]-f[i+1] for i in f if i+1 in f and f[i]>f[i+1]}
    best=unit*T12[n]
    for v in slopes:
        u=v*(unit+2*beta)
        c=min(unit*y+u*i for i,y in f.items())
        d=min(unit*(y+v*i) for i,y in f.items())
        best=max(best,(k*c+(n-k)*d)//(2*v))
    return best

@cache
def costs(k,j,inside,t,p):
    """t neighbours in Y, p in C in one comparison. k is the surviving C count."""
    N=67-j
    d=t+p
    out=[]
    for side in (1,0):
        size=k if side else N-k
        hits=p if side else t
        for beta in rates:
            val=unit*(2*hits*d-size*d)
            if side==inside:
                val+=2*tangent(N-1-d,k-inside-p,beta)
            val+=2*beta*(hits*(p+inside*d)-size*inside*d)
            out.append(val)
    return tuple(out)

@cache
def both(k,j,t,R,h):
    opts=[]
    for i in range(h+1):
        r=costs(k,j,1,t,R+i)
        b=costs(k,j,1,t,R+h-i)
        opts.append([x+y for x,y in zip(r,b)])
    return tuple(map(min,zip(*opts)))

def append(rows,eq,m,j):
    k=31+m-j
    extra=[]
    eq.update(['delete','pureLoss'])
    def terminal(hit,w,v,vals):
        d={'delCost':w,('flow',v):-1,**hit}
        for i,x in enumerate(vals):
            d['slack',i]=-x
        extra.append((v,d))
    for v,d in rows:
        kind=v[0]
        if kind not in ('Y','A','I','M'):continue
        d['flow',v]=1
        eq.add(('flow',v))
        if kind=='Y':
            _,b,p=v
            for i in range(min(p,j)+1):
                vals=costs(k,j,0,b-p,p-i)
                terminal(dict(pureLoss=-i),2*i,v,[2*x for x in vals])
        else:
            _,b,h,R=v
            t=b-R
            if kind=='A':
                terminal(dict(delete=1,pureLoss=t,internal=h+R,lostM=h,lostB=R,
                              first=2*b+h),2*b+h,v,())
            for i in range(min(R,j)+1):
                for q in range(min(h,j-i)+1):
                    terminal(dict(lostB=-i,lostM=-q,internal=-i-q,
                                  activeHits=q if kind=='A' else 0),
                             2*i+q,v,both(k,j,t,R-i,h-q))
    for _,d in extra:
        d['upperInternal']=-d.get('internal',0)
    rows.extend(extra)
    turan=j*j//3
    return dict(delete=j,upperInternal=-2*turan,activeHits=8*j-turan)
