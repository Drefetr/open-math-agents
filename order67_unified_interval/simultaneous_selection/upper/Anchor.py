"""Last high-active-order cut at e=24. All arithmetic uses Python integers."""
from Triple import HERE,model,terminal
from Residual import compute
import json

def active_range(low,e):
    M=model(14,e,low,34,0,18,False)
    old,M.cols=M.cols,[]
    for v,s,c in old:
        if v[0]=='vertex':
            _,d,b,t,k,f,r,a=v
            if d==b==13:
                if b-t>4:
                    continue
                c['raw',(b,t,f,1)]=-198-2*(0,0,1,3,3)[b-t]
            if b-t-r>34-low-int(b<6 and not f):
                continue
            c['oneSlack']=13-d
        M.add(v,s,c)
    M.rhs['oneSlack']=1
    M.keys=sorted(set(M.rhs).union(*(set(c) for _,_,c in M.cols)),key=lambda x:(x not in M.eq,str(x)))
    M.start=len(M.cols)
    return M

def replay():
    assert [terminal(j) for j in (1,2,3)]==[12,63,56]
    M=active_range(33,24)
    result=compute(M,json.loads((HERE/'Anchor24.json').read_text()))
    for a,e,expected in [(33,24,-3455325863068999),(34,24,-7456978532589918),
                         (34,22,-2938968471427438)]:
        cuts=[result[a,e,d] for d in range(e,e+19)]
        assert max(cuts)==expected<0
        print(a,e,'largest corrected numerator',max(cuts))
if __name__=='__main__':
    replay()
