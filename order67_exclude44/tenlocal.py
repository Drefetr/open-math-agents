"""Full row and link consistency after deleting a vertex with an independent or star link."""
import leaflink as ll
from proof import *
def peel(a,h):
    return not any(a[j]&h for j in h) or any(h-{j}<=a[j] for j in h)

def centers(a,r,x):
    b=[s-{x,11} for s in a[:11]]
    def valid(M):
        y=M-{x,11}
        c=[s|{x} if j in y else s for j,s in enumerate(b)]
        c[x]=y
        h=(a[11]-{x})|({x} if 11 in M else set())
        if not peel(c,h):return True
        return sig(c) in (ll.base if len(h)>1 else ll.first)
    return [m for m in {frozenset(M) for M,k,p in r if x in M} if valid(m)]
ll.centers=centers
def test(t,ext,w,F):
    a=graph(t)
    a.append({j for j in range(11) if ext>>j&1})
    for j in a[11]:a[j].add(11)
    while max(w)<=2 and viable(a,w):
        r=[(M,k,p) for M,k,p in ll.rows(a,w) if 11 not in M or all(not a[j]&a[11]&M for j in a[11]&M)]
        if any(not any(all(j in M for j in range(11) if f>>j&1) for M,k,p in r) for f in F):return False
        for i in sorted(range(11),key=lambda i:(i not in a[11],w[i])):
            if not ll.possible(a,w,r,i,F,50000 if w[i]<2 else 1000):
                w[i]+=1;break
        else:return True
    return False

if __name__=='__main__':
    folder=Path(sys.argv[1])
    forced={t:q for t,_,*q in (map(int,l.split()) for l in open(folder/'forced'))}
    for l in open(folder/sys.argv[3]).readlines()[int(sys.argv[2])::6]:
        t,m,*w=map(int,l.split())
        if test(t,m,w,forced[t]):print(t,m,*w,flush=True)
