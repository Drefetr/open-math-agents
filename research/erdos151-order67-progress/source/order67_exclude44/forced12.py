from leaves import cost
from proof import *
def check(a,F):
    T={1<<i|1<<j|1<<k for i,h in enumerate(a) for j in h for k in h&a[j]}
    M=[m for m in range(4096) if 4<=m.bit_count()<=7 and not any(m&t==t for t in T)]
    w=[max(0,len(h)-6) for h in a]
    while max(w)<=2 and viable(a,w):
        M=[m for m in M if sum(w[j] for j in range(12) if m>>j&1)<=10]
        if any(not any(m&f==f for m in M) for f in F):return 'row'
        for i,h in enumerate(a):
            for j in h:
                if i>j and cost(M,[[f] for f in F if f>>j&1],i)+len(h&a[j])>5:return 'edge'
        z=[max(w[i],cost(M,[[f] for f in F],i)+len(h)-8) for i,h in enumerate(a)]
        if z==w:return 'pass'
        w=z
    return 'weight'
if __name__=='__main__':
    for l,g in zip(open(sys.argv[1]),open(sys.argv[2]),strict=True):
        e,*r=map(int,l.split());_,*F=map(int,g.split())
        a=[{j for j in range(12) if m>>j&1} for m in r]
        print(check(a,F),l.strip(),flush=True)
