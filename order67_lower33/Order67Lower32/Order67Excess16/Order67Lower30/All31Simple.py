"""One summed width inequality after taking every high as a root."""
def apply(M,hi):
    import Order67Small29 as S
    assert M.H==31 and 30<=hi<=46
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            total=6*((31-2*t)*(d+b)+2*(13-d)*(h-a))
            total+=(31-t)*(5-b)*f+t*r
            if b>=6:
                drop=(0,8,14,16)[min(r+a,3)]
                j=max(0,1+(hi-drop-14)//8)
                assert j>=1
                penalty=min(24*S.T[12][66-d-z]+96*z+127*(z>0) for z in range(j+1))
                total+=6*min(2*(h*h//4),h*k)-penalty
            c['allHigh']=total
        elif v[0]=='mark':
            _,x,y=v
            c['allHigh']=sum(-12*(13+q[0])+q[0]-q[1]-(5-q[0])*q[2] for p,q in ((x,y),(y,x)) if p[0]>=6)
    keys=set(M.rhs)
    for _,_,c in M.cols: keys.update(c)
    M.keys=sorted(keys,key=lambda x:(x not in M.eq,str(x)))
    return M
