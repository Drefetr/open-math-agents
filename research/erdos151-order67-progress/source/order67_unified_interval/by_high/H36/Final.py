from All import summed
def end(a,m,j,hit,U,B,WC,K=9):
    assert WC==534
    rows,labels,s,rhs=summed(a,m,j,hit,U,B,WC)
    for v,c in rows:
        kind=v[0]
        if c.get(('flow',v),0)<0:continue
        if kind=='A':
            _,b,h,R,L=v
            high=(12,16,20,26,31,37)[h-8]
            c['max',b,h,R]=high-L
            c['local','A',b,h,R]-=(2,1,0,0,0,0)[h-8]
            if K>=7 and b-R<=9-K:
                for i in range(7,13):c['tr',i]=max(0,h-i)
                c['positions']=1
            if b+h<13:c['sat']=-1
        if kind=='C':
            _,b,p,A,u,h,R,L=v
            high=(12,16,20,26,31,37)[h-8]
            c['maxedge',b,p,u,h,R]=high-L
        if kind=='full':
            _,b,p,l,q,C,z,k,kz=v
            if b==12 and z==3 and k>K:c['impossible']=-1
    if K>=7:
        for i in range(7,13):rhs['tr',i]=max(0,2*K+15-3*i)
        rhs['positions']=3
    labels+=sorted((set(rhs)|set().union(*(set(c) for v,c in rows)))-set(labels)-{'width'},key=str)
    return rows,labels,s,rhs
