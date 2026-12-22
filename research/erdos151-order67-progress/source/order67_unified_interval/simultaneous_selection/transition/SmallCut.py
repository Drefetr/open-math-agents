"""Small exterior cut proof. Only integer operations and Python stdlib."""
from functools import cache, reduce
from itertools import combinations, permutations

if not __debug__:
    raise SystemExit("Enable Python assertions")

def indices(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask -= x

def transpose(A):
    return tuple(sum(1<<i for i,u in enumerate(A) if u>>j&1)
                 for j in range(max(A).bit_length()))

@cache
def maps(degrees):
    # All permutations preserving the sorted degrees on the smaller side.
    p = [()]
    for d in degrees:
        p = [s+tuple(i+len(s) for i in t) for t in permutations(range(d)) for s in p]
    return [[sum(1<<t[j] for j in indices(u)) for u in range(1<<len(t))] for t in p]

def sorted_form(A):
    deg = [t.bit_count() for t in transpose(A)]
    order = sorted(range(len(deg)), key=lambda i: -deg[i])
    rows = [sum((u>>j&1)<<i for i,j in enumerate(order)) for u in A]
    perms = maps(tuple(deg.count(x) for x in sorted(set(deg),reverse=True)))
    return min(tuple(sorted(f[u] for u in rows)) for f in perms)

def canonical(A):
    if len(A) < max(A).bit_length():
        return transpose(sorted_form(transpose(A)))
    return sorted_form(A)

def boards(limit, connected):
    B = {(1,)}
    for n in range(1,limit+1):
        yield n,B
        if n==limit:
            return
        more=set()
        for A in B:
            T=transpose(A)
            for j in range(len(T)+1):
                if j<len(T) and T[j].bit_count()==5:
                    continue
                for i,row in enumerate(A):
                    if not row>>j&1:
                        more.add(canonical(A[:i]+(row|1<<j,)+A[i+1:]))
                if not connected or j<len(T):
                    more.add(canonical(A+(1<<j,)))
        B=more

def edges(A):
    return tuple((x,y) for x,y in combinations(range(len(A)),2) if A[x]&A[y])

def triangles(E):
    return [I for I in combinations(range(len(E)),3)
            if len(set(sum((E[i] for i in I),())))==3]

def common(A,E,I):
    return reduce(int.__and__,(A[x] for i in I for x in E[i]))

def exterior(A, pinned):
    # Y edges with a common active neighbour. In the free case enlarge
    # only single-intersection pairs, never creating an internal triangle
    # among the neighbours of one active vertex.
    Y=edges(A)
    if pinned:
        for k in range(1<<len(Y)):
            E=tuple(Y[i] for i in indices(k))
            if any(all(x not in e for e in E) for x in range(len(A))):
                continue
            if not any(common(A,E,I) for I in triangles(E)):
                yield E
        return
    double=[i for i,(x,y) in enumerate(Y) if (A[x]&A[y]).bit_count()>1]
    masks={0}
    for i in double:
        masks |= {m|1<<i for m in masks}
    for I in triangles(Y):
        if common(A,Y,I):
            t=sum(1<<i for i in I)
            masks={k for m in masks for k in ([m] if m&t else [m|1<<i for i in I])}
    for m in masks:
        if any(i not in double and m^(1<<i) in masks for i in indices(m)):
            continue
        yield tuple(e for i,e in enumerate(Y) if not m>>i&1)

@cache
def block(n,i,c):
    # Bit k set if and only if colouring k uses colour c at edge i.
    b=(1<<(1<<i))-1
    for j in range(i+1,n):
        b|=b<<(1<<j)
    return b<<(c<<i)

def excluded(A,E,Ypairs,signs,pinned):
    n=len(E)
    valid=(1<<(1<<n))-1
    if pinned:
        for i,j,k in triangles(E):
            for c in (0,1):
                valid &= ~(block(n,i,c)&block(n,j,c)&block(n,k,c))
    for s in signs:
        bad=0
        for i,P in enumerate(Ypairs):
            for u,v in P:
                if u<0 or not (s>>u ^ s>>v)&1:
                    bad |= block(n,i,s>>v&1)
        valid &= bad
        if not valid:
            return 'all'
    # The remaining colourings each prevent every crossing assignment.
    # Can we choose an exterior colouring avoiding all of them?
    for i,j in combinations(range(n),2):
        if not set(E[i])&set(E[j]):
            continue
        diff=block(n,i,0)^block(n,j,0)
        if common(A,E,(i,j)) and not valid & ~diff:
            return 'path'
        if pinned and tuple(sorted(set(E[i])^set(E[j]))) in E and not valid & diff:
            return 'flip'
    if pinned:
        for I in combinations(range(n),4):
            deg=[sum(x in E[i] for i in I) for x in range(len(A))]
            if deg.count(2)!=4:
                continue
            # Both missing diagonals are known nonedges by K4-freeness.
            if not all(common(A,E,(i,j)) for i,j in combinations(I,2)
                       if set(E[i])&set(E[j])):
                continue
            if not valid & reduce(int.__and__,(block(n,i,0) for i in I)):
                return 'square'
    return None

def overlaps(A,E,pinned):
    T=transpose(A)
    lab=[(x,a) for x,row in enumerate(A) if x>=pinned for a in indices(row)]
    m=len(lab)
    P=[[(lab.index((x,a)) if x>=pinned else -1,lab.index((y,a)))
        for a in indices(A[x]&A[y])] for x,y in E]
    yp=sum(map(len,P))
    if not pinned and (yp<=len(A) or any(sum(len(p) for e,p in zip(E,P) if x in e)<2
                                         for x in range(len(A)))):
        return
    allowed=[]
    for a,b in edges(T):
        mask=T[a]&T[b]
        if any(mask>>x&mask>>y&1 for x,y in E):
            continue
        pairs=tuple((lab.index((x,a)),lab.index((x,b))) for x in indices(mask) if x>=pinned)
        if pairs:
            allowed.append(pairs)
    if not pinned and yp+sum(map(len,allowed))<=m:
        return
    # Enumerate exact L in the pinned case, or maximal L compatible with
    # some choice of the bipartition at every row in the free case.
    if pinned:
        systems={tuple(allowed[j] for j in indices(k)) for k in range(1<<len(allowed))}
    else:
        first=sum(1<<i for i,(x,a) in enumerate(lab) if i==0 or lab[i-1][0]!=x)
        systems={tuple(p for p in allowed if all((k>>a ^ k>>b)&1 for a,b in p))
                 for k in range(1<<m) if not k&first}
    for system in systems:
        L=sum(system,())
        if not pinned and (not L or len(L)+yp<=m):
            continue
        signs=[k for k in range(1<<m) if all((k>>a ^ k>>b)&1 for a,b in L)]
        if not signs:
            continue
        if pinned and any(x==0 and not any(all(not s>>v&1 for u,v in pair) for s in signs)
                          for (x,y),pair in zip(E,P)):
            continue
        result=excluded(A,E,P,signs,pinned)
        assert result, (A,E,L)
        yield result

def verify():
    from collections import Counter
    for pinned,limit in [(0,10),(1,5)]:
        for m,B in boards(limit,not pinned):
            C=Counter()
            for board in B:
                for A in ([(q,)+board for q in range(1,1<<max(board).bit_length())] if pinned else [board]):
                    T=transpose(A)
                    if max(t.bit_count() for t in T)>5:
                        continue
                    if not pinned:
                        if sum(t.bit_count()**2//4 for t in T)<=len(A):
                            continue
                        if len(T)<2 or (len(T)==2 and (T[0]&T[1]).bit_count()==1):
                            continue
                    for E in exterior(A,pinned):
                        C.update(overlaps(A,E,pinned))
            print('pinned' if pinned else 'free',m,len(B),dict(C),flush=True)

if __name__=='__main__':
    verify()
