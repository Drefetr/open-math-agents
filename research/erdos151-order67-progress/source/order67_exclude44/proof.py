"""Two rounds of exchange and a conflict cover for eleven residual positions."""
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,'../order67_exchange45')
from reduce import graph

if not __debug__:
    raise RuntimeError("Assertions required")

def viable(a,w):
    return max(w)<=3 and all(sum(w[j] for j in h)<=[12,11,11,8][w[i]]
                            for i,h in enumerate(a))

def masks(a):
    tri={1<<i|1<<j|1<<k for i in range(11) for j in a[i] for k in a[i]&a[j]}
    return [m for m in range(2048) if all(t&m!=t for t in tri)]

def bound(a,cuts,w):
    # A row is one outside vertex's neighbourhood in the residual.
    rows=[m for m in masks(a) if m.bit_count()>=4 and
          sum(w[j] for j in range(11) if m>>j&1)<=12]
    families={f:[m for m in rows if m&f==f] for f in {f for c in cuts for f in c}}
    def cost(i):
        hit={}
        j=0
        for c in cuts:
            if all(f>>i&1 for f in c):
                for f in c:
                    for m in families[f]:
                        hit[m]=hit.get(m,0)|(1<<j)
                j+=1
        opts=set(hit.values())
        opts=[m for m in opts if not any(m!=n and m&n==m for n in opts)]
        @lru_cache(None)
        def dp(u):
            if not u:return 0
            return 1+min((dp(u&~m) for m in opts if m&u&-u),default=100)
        return dp((1<<j)-1)
    return [max(w[i],len(h)+cost(i)-8) for i,h in enumerate(a)]

def sig(a):
    return tuple(sorted(tuple(sorted(len(a[j]) for j in h)) for h in a))
def lift(a,w,ok):
    rows=masks(a)
    for i,h in enumerate(a):
        d=len(h)
        if d<5:continue
        b=[s-{i} for s in a]
        def valid(m):
            y={j for j in range(11) if m>>j&1 and j!=i}
            c=[s|{i} if j in y else s for j,s in enumerate(b)]
            c[i]=y
            return sig(c) in ok
        if valid(0):continue
        w[i]=max(w[i],d-6)
        if w[i]>d-5:continue
        if not any(m>>i&1 and valid(m) for m in rows):
            w[i]=max(w[i],d-4)
    return w
def read(path):
    cuts=[]
    index={}
    for line in open(path):
        f=list(map(int,line.split()))
        cuts.append(sum(1<<index.setdefault(x,len(index)) for x in f))
    present=set(cuts)
    low=[]
    for c in sorted(cuts,key=int.bit_count):
        p=(c-1)&c
        while p and p not in present:p=(p-1)&c
        if not p:low.append(c)
    return [[f for f,j in index.items() if c>>j&1] for c in low]
def exact(a,cuts,limit=11):
    rows={m for m in masks(a) if m.bit_count()>=4}
    rows=sorted(m for m in rows if not any(m|1<<i in rows for i in range(11) if not m>>i&1))
    D={f:sum(1<<j for j,m in enumerate(rows) if m&f==f) for c in cuts for f in c}
    choices=set()
    for c in cuts:
        u=0
        for f in c:u|=D[f]
        choices.add(u)
    q=[]
    for u in sorted(choices,key=int.bit_count):
        if not any(u&v==v for v in q):q.append(u)
    cov=[sum(1<<i for i,u in enumerate(q) if u>>j&1) for j in range(len(rows))]
    opt=[[cov[j] for j in range(len(rows)) if u>>j&1] for u in q]
    @lru_cache(None)
    def dp(s,k):
        if not s:return True
        if k==0:return False
        return any(dp(s&~m,k-1) for m in opt[(s&-s).bit_length()-1])
    ok=dp((1<<len(q))-1,limit)
    return ok,len(rows),len(q),dp.cache_info().currsize

def main(folder):
    import subprocess
    tmp=Path(folder).resolve()
    codes=[int(l.split()[1]) for l in Path('../order67_exclude45/residual11_exc.txt').read_text().splitlines()]
    lines=Path(tmp/'forced').read_text().splitlines()
    assert len(set(codes))==len(lines)==1001
    ok={sig(graph(t)) for t in codes}
    first={}
    for code,l in zip(codes,lines):
        t,_,*F=map(int,l.split())
        assert t==code
        a=graph(t)
        w=bound(a,[[f] for f in F],[0]*11)
        if viable(a,w) and viable(a,lift(a,w,ok)):first[t]=w
    assert [t for t,w in first.items() if max(w)<=1]==[8624533838211272]
    assert {t:w for t,w in first.items() if max(w)<=2} == {t:w for t,*w in (map(int,l.split()) for l in open("first10.txt"))}
    print('First round',len(first),flush=True)
    ok={sig(graph(t)) for t in first}
    second={t:w for t,w in first.items() if viable(graph(t),lift(graph(t),w,ok))}
    print('Second round',len(second),flush=True)
    left=[]
    for t,w in second.items():
        a=graph(t)
        path=tmp/str(t)
        with open(path,'w') as out:
            subprocess.run([tmp/'cuts',str(t)],stdout=out,check=True)
        cuts=read(path)
        start=tuple(w)
        while viable(a,w):
            z=bound(a,cuts,w)
            if z==w:break
            w=z
        possible,n,q,states=exact(a,cuts)
        print(t,*start,'|',len(path.read_text().splitlines()),len(cuts),n,q,states,'|',viable(a,w),possible,flush=True)
        if viable(a,w) and possible:left.append(t)
    assert left==[8426485111528648]
    a=graph(left[0])
    assert second[left[0]][8:]==[3,3,3]
    assert sum(len(h)<=5 for h in a)==1
    assert all(i not in a[8] and len(a[8]&a[i])>=6 for i in [9,10])
    print('Last code fails peer test.')
if __name__=='__main__':main(sys.argv[1])
