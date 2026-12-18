"""One summed width inequality after taking every high as a root."""
def apply(M,hi):
    import Order67Small29 as S
    assert M.H==31 and 14<=hi<=46
    for v,_,c in M.cols:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            h=d-b
            total=(31-2*t)*(d+b)+2*(13-d)*(h-a)
            if b>=6:
                drop=(0,8,14,16)[min(r+a,3)]
                j=(1 if hi-drop<=22 else 1+(hi-drop-14)//8)
                penalty=min(4*S.T[12][66-d-z]+16*z for z in range(j+1))
                total+=min(2*(h*h//4),h*k)-penalty
            c['allHigh']=total
        elif v[0]=='mark':
            _,x,y=v
            c['allHigh']=-2*sum(13+q[0] for p,q in ((x,y),(y,x)) if p[0]>=6)
    keys=set(M.rhs)
    for _,_,c in M.cols: keys.update(c)
    M.keys=sorted(keys,key=lambda x:(x not in M.eq,str(x)))
    return M
