from proof import *
from link9 import links,L,combinations
base={sig(graph(int(l.split()[1]))) for l in open('../order67_exclude45/residual11_exc.txt')}
first={sig(graph(int(l.split()[0]))) for l in open('first10.txt')}
def sub(a,M):
    return tuple(sorted(tuple(sorted(len(a[j]&M) for j in a[i]&M)) for i in M))
def centers(a,r,x):
    b=[s-{x,11} for s in a[:11]]
    def valid(M):
        y=M-{x,11}
        c=[s|{x} if j in y else s for j,s in enumerate(b)]
        c[x]=y
        return sig(c) in (base if 11 in M and 11 not in a[x] else first)
    return [m for m in {frozenset(M) for M,k,p in r if x in M} if valid(m)]
L10=list(links(10))
@lru_cache(None)
def catalogue(n,d):
    out={}
    for a in (L10 if n==10 else L):
        if len(a)!=n:continue
        for H in combinations(range(n),d):
            g=sub(a,set(H))
            out.setdefault(g,[]).append((a,set(H)))
    return out
def embeds(a,x,n):
    h=a[x]
    for b,H in catalogue(n,len(h)).get(sub(a,h),[]):
        C=set(range(n))-H
        groups=sorted(h,key=lambda j:-len(a[j]&h))
        def go(m):
            if len(m)==len(h):
                yield m.copy()
                return
            j=groups[len(m)]
            for v in H-set(m.values()):
                if len(b[v]&H)!=len(a[j]&h):continue
                if all((k in a[j])==(u in b[v]) for k,u in m.items()):
                    m[j]=v
                    yield from go(m)
                    del m[j]
        for m in go({}):
            yield b,C,m

def possible(a,w,r,x,F,budget=1000):
    h=a[x];n=w[x]+8
    z=centers(a,r,x)
    z=set(z)
    req=[{j for j in range(11) if f>>j&1} for f in F if f>>x&1]
    opt={}
    for M,k,p in r:
        if x in M:opt.setdefault(frozenset(M&h),[]).append((M,k,p))
    for b,C,m in embeds(a,x,n):
        if not any(b[u]&C for u in C):continue
        choices={}
        for u in C:
            star=not any(b[v]&(C-{u}) for v in C-{u})
            key=frozenset(j for j,v in m.items() if v in b[u])
            choices[u]=[(M,k) for M,k,p in opt.get(key,[]) if (not star or frozenset(M) in z) and len(b[u])<=4+k and p>=len(b[u]&C)]
        if any(not o for o in choices.values()):continue
        if any(not any(f<=M for o in choices.values() for M,k in o) for f in req):continue
        order=sorted(C,key=lambda u:len(choices[u]))
        steps=0
        def go(s,rem,cap):
            nonlocal steps
            steps+=1
            if steps>budget:return True
            if not rem and len(s)==len(C):return True
            if len(s)==len(C):return False
            if any(not any(f<=M for v in order[len(s):] for M,k in choices[v]) for f in rem):return False
            u=order[len(s)]
            for M,k in choices[u]:
                if k>cap:continue
                if any(any(a[j]&M&N for j in M&N) for v,(N,l) in s.items() if v in b[u]):continue
                if sum(w[j] for j in M)+sum(l for v,(N,l) in s.items() if v in b[u])>[10,9,9][k]:continue
                if any(sum(w[j] for j in N)+k>[10,9,9][l] for v,(N,l) in s.items() if v in b[u]):continue
                s[u]=(M,k)
                if go(s,[f for f in rem if not f<=M],cap-k):return True
                del s[u]
            return False
        if go({},req,[12,11,11,8][w[x]]-sum(w[j] for j in h)):return True
    return False
D=[{sub(a,set(range(n))-h-{i}) for a in L+L10 if len(a)==n for i,h in enumerate(a)} for n in [8,9,10]]
def rows(a,w):
    for m in masks([s-{11} for s in a[:11]]):
        for leaf in (0,1):
            if not 3<=m.bit_count()+leaf<=7:continue
            M={j for j in range(11) if m>>j&1}
            if leaf:M.add(11)
            g=sub(a,M)
            for k in range(3):
                if g not in D[k] or sum(w[j] for j in M)>[10,9,9][k]:continue
                if any(k+sum(w[i] for i in a[j])>[12,11,11][w[j]] for j in M):continue
                yield M,k,7+k-len(M)
if __name__=='__main__':
    forced={t:q for t,_,*q in (map(int,l.split()) for l in open(sys.argv[2]))}
    for l in open('leaves.txt').readlines()[int(sys.argv[1])::6]:
        t,y,*w=map(int,l.split())
        a=graph(t);a.append({y});a[y].add(11);w.append(0)
        while max(w)<=2 and viable(a,w):
            r=list(rows(a,w))
            if any(not any(all(j in M for j in range(11) if f>>j&1) for M,k,p in r) for f in forced[t]):break
            for i in sorted(range(11),key=lambda i:(i!=y,w[i])):
                if not possible(a,w,r,i,forced[t]):
                    w[i]+=1;break
            else:
                raise RuntimeError((t,y,w))
        print(t,y,"excluded")
