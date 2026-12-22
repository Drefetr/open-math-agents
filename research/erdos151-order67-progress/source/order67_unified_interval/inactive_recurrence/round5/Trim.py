"""Apply certified prices to remaining all-active records."""
from Verify import *

def configure(m,U,B,base):
    rows,rhs,labels,s=system((0,m,1),U,B,base)
    eq=set(labels[:s])|{'e','D','u','T'}
    eq.intersection_update(labels)
    for v,c in rows:
        if 'x' in c:c['minusX']=-c['x']
        if 'upper' in c:c['lower']=-c['upper']
    labels=sorted(eq,key=str)+sorted((set(labels)|{'minusX','lower'})-eq,key=str)
    return rows,rhs,labels,len(eq)

def keybound(e,c,d,mask):
    m=int(c>0)
    rhs=dict(e=e+c,D=d,u=d-e-c,T=c,x=(mask&-mask).bit_length()-1,minusX=1-mask.bit_length(),strict=25392-1524*(e+c))
    U=1206-d-rhs['u']+8*m-c-2*rhs['minusX']
    return m,U//2*2,rhs

def jobset():
    runs={}
    for k,(_,v) in domain().items():
        H,a,E,D,e,j=k
        if a!=33 or j!=1:continue
        for c in (0,5,6,7):
            if e+c>D:continue
            key=e,c,D
            runs[key]=runs.get(key,0)|v
    return runs

def solve_job(job):
    from Discover import price
    key,mask=job
    m,U,rhs=keybound(*key,mask)
    U=min(U,1378 if m else 1386)
    B=25 if m else 27
    if key[0]+key[1]>=24:
        return key,[],0
    proof=[]
    for i in range(30):
        sys=configure(m,U,B,rhs)
        changed=False
        for target in ('width','B','minusX','x'):
            p,t=price(sys,target)
            if target=='width':
                if t>=U:continue
                U=t//2*2
            elif target=='B':
                if t>=2*B:continue
                B=t//2
            elif target=='x':
                if -t<=rhs['x']:continue
                rhs['x']=-t
            elif target=='minusX':
                if -t<=rhs['minusX']:continue
                rhs['minusX']=-t
            proof.append((target,p))
            changed=True
            break
        if U<0 or B<0 or rhs['x']>-rhs['minusX'] or not changed:break
    if U<0 or B<0 or rhs['x']>-rhs['minusX']:result=0
    else:result=mask&((2<<(-rhs['minusX']))-(1<<rhs['x']))
    print(key,U,B,rhs['x'],-rhs['minusX'],len(proof),result.bit_count(),flush=True)
    return key,proof,result

if __name__=='__main__':
 from multiprocessing import Pool
 with Pool(5) as pool:
    data=pool.map(solve_job,jobset().items(),chunksize=1)
 (HERE/'Trial.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
