"""Additional necessary conditions when a ten-pivot residual has a leaf."""
from proof import graph, sig, masks, lift, read, viable, exact, Path, sys, lru_cache
import subprocess

def demands(cuts,i):
    return [c for c in cuts if all(f>>i&1 for f in c)]

def cost(rows,cuts,i):
    u=demands(cuts,i)
    o={sum(1<<j for j,c in enumerate(u) if any(m&f==f for f in c))
       for m in rows if m>>i&1}
    o={m for m in o if not any(m!=n and m&n==m for n in o)}
    @lru_cache(None)
    def dp(s):
        if not s:return 0
        return 1+min((dp(s&~m) for m in o if m&s&-s),default=100)
    return dp((1<<len(u))-1)

def main(tmp,first):
    allowed={sig(graph(t)) for t in first}
    for t,w in first.items():
        a=graph(t)
        path=tmp/str(t)
        with open(path,'w') as out:
            subprocess.run([tmp/'cuts',str(t)],stdout=out,check=True)
        cuts=read(path)
        if not exact(a,cuts,10)[0]:continue
        M=[m for m in masks(a) if 4<=m.bit_count()<=7]
        z=[0]*11
        lift(a,z,allowed)
        for y,h in enumerate(a):
            b=w.copy()
            b[y]=max(b[y],z[y]+(z[y]>0),len(h)-5)
            while max(b)<=2 and viable(a,b):
                r=[m for m in M if sum(b[j] for j in range(11) if m>>j&1)<=10]
                v=[max(b[i],len(g)+cost(r,cuts,i)+(i==y)-8) for i,g in enumerate(a)]
                if v==b:
                    print(t,y,*b)
                    break
                b=v
if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(),{t:w for t,*w in (map(int,l.split()) for l in open(sys.argv[2]))})
