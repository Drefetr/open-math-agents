from Detailed import detailed
from Terminal import costs,both
def summed(a,m,j,hit,U,B,WC):
    assert (a,m,j,hit)==(31,0,1,1)
    rows,labels,s,rhs=detailed(a,m,j,hit,U,B,WC)
    for v,c in rows:
        kind=v[0]
        if c.get(('flow',v),0)<0:continue
        if kind=='A':
            _,b,h,R,L=v
            opt=((30-R-h,both(30,1,b-R,R,h)),(h,both(30,1,b-R,R,h-1)),(R,both(30,1,b-R,max(0,R-1),h)))
        elif kind=='Y':
            _,b,p=v
            opt=((2*(31-p),costs(30,1,0,b-p,p)),(2*p,costs(30,1,0,b-p,max(0,p-1))))
        else:opt=[]
        if opt:
            for i in range(10):c['avg',i]=-sum(k*t[i] for k,t in opt)
        c['omit']=5*c['all',0] if ('all',0) in c else 0
        if kind=='A':
            c['omit']+=12000*c['rankcost']-2000*(b-R)*(L-h)
    labels+=sorted(set().union(*(set(c) for v,c in rows))-set(labels)-{'width'},key=str)
    rhs['rank']=rhs['rankcost']=6
    return rows,labels,s,rhs
