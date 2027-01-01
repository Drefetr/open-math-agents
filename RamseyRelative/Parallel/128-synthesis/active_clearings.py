"""Exact checks for ActiveClearings, with conflicts recomputed on each output."""
from functools import lru_cache
from itertools import combinations
from random import Random

from seed_payment import conflicts, subsets


def safe(s, clauses):
    return all(not e <= s for e in clauses)


def control(t, q):
    edges = set()

    def path(*seq):
        for u,v in zip(seq,seq[1:]):
            edges.add(frozenset((u,v)))

    path('y','star')
    R = {'star'}
    labels = frozenset('xz')
    gates = set()
    for i in range(q):
        r = ('r',i)
        R.add(r)
        for a in ['y','x','z',('d',i)]:
            path(r,a)
    for i in range(t):
        ports = []
        for label in labels:
            a,bp,b,ap = [(i,label,j) for j in range(4)]
            path(label,a,bp,b,ap,label)
            R.update((a,b))
            ports.append((a,ap))
        if i == 0:
            continue
        c,w = ('c',i),('w',i)
        gates.add(c)
        path('y',c)
        for u in ports[0]:
            for v in ports[1]:
                path(u,v)
        for u in ports[0]+ports[1]:
            path(w,u,c)
        cycle = [(i,j) for j in range(4)]
        path(w,*cycle,w)
        R.update(cycle[::2])
    ground = frozenset().union(*edges)
    original = conflicts(ground,edges)
    C = q+6*t-1
    assert len(R)==C and safe(R,original)
    bare = {e for e in original if 'y' in e and len(e)==2}
    assert len(bare)==q+t
    live = {e-{'y'} for e in bare if any(safe((e-{'y'})|{x},original) for x in labels)}
    assert live == {frozenset([v]) for v in gates|{'star'}}
    for B in subsets(labels):
        ins = B|{'y'}
        forced = set().union(*(e&R for e in original if e<=R|ins and len(e&R)==1))
        assert len(forced)==q+1+t*len(B) and safe((R-forced)|ins,original)

    # Condition only on the three specified vertices. Optimize over all
    # remaining vertices by splitting the conflict incidence components.
    def ranks(deleted, bonus):
        V = ground-deleted
        clauses = conflicts(V,edges)
        fixed = (labels|{'y'})&V

        @lru_cache(None)
        def solve(U,F):
            if frozenset() in F:
                return -10**7, frozenset()
            if not F:
                return len(U), U
            part = next(iter(F))
            while True:
                new = part.union(*(e for e in F if e&part))
                if part==new:
                    break
                part = new
            if part!=U:
                left = frozenset(e for e in F if e<=part)
                i,A = solve(part,left)
                j,B = solve(U-part,F-left)
                return i+j,A|B
            x = max(part,key=lambda v:sum(v in e for e in F))
            i,A = solve(U-{x},frozenset(e for e in F if x not in e))
            j,B = solve(U-{x},frozenset(e-{x} for e in F))
            j += 1
            return max(i,j),(A if i>=j else frozenset())|(B|{x} if j>=i else frozenset())

        values = {}
        for picked in subsets(fixed):
            F = frozenset(e-picked for e in clauses if not e&(fixed-picked))
            k,seen = solve(V-fixed,F)
            values[picked] = k+len(picked)+bonus*len(picked&labels),seen|picked
        best = max(v for v,_ in values.values())
        support = frozenset().union(*(a for v,a in values.values() if v==best))
        return best,support,values

    cap,seen,values = ranks(set(),0)
    assert cap==C and seen==ground
    for B in subsets(labels):
        assert max(v for s,(v,_) in values.items() if B|{'y'}<=s)==C-(t-1)*len(B)
    for K,j in [(gates,0),(gates|{'y','star'},1)]:
        cap,_,_ = ranks(K,t-1)
        assert cap==C-j and 2*(t-1)-len(K)==t-1-2*j
        assert safe(R-K,conflicts(ground-K,edges))
    print(f"t={t} q={q}: cap {C}, all {len(seen)} vertices in maxima, gains {t-1}/{t-3}")


def random_checks():
    rng = Random(151)
    V = frozenset(range(8))
    count = multiple = vetoes = 0
    for _ in range(90):
        E = {frozenset(p) for p in combinations(V,2) if rng.random()<.35}
        if any(all(frozenset(p) in E for p in combinations(S,2)) for S in combinations(V,4)):
            continue
        F = conflicts(V,E)
        ok = {s for s in subsets(V) if safe(s,F)}
        C = max(map(len,ok))
        for Y in sorted(ok,key=lambda s:(len(s),sorted(s))):
            if not 1<=len(Y)<=3:
                continue
            pool = V-Y-set().union(*(e for e in E if e&Y))
            for A in subsets(pool):
                if not 1<=len(A)<=2:
                    continue
                a = min(C-len(s)-len(s&A) for s in ok if Y<=s and s&A)
                if a<0:
                    continue
                records = [e for e in F if e&Y and any((e-Y)|{x} in ok for x in A)]
                vetoes += sum(bool(e&Y) for e in F)-len(records)
                D = next(d for d in subsets(V-Y-A) if all(d&e for e in records))
                parts = {v:set() for v in D}
                for e in records:
                    parts[min(e&D)].update(e&Y)
                I = max((s for s in subsets(D) if all(not parts[u]&parts[v]
                         for u,v in combinations(s,2))),key=len)
                K = frozenset(sorted(D-I)[a:])
                new = conflicts(V-K,E)
                for S in subsets(V-K):
                    if safe(S,new):
                        assert len(S)+len(S&A)<=C
                count += 1
                multiple += len(I)>1
    assert count and multiple and vetoes
    print("Cover checks, multiple free points, excluded records:",count,multiple,vetoes)


if __name__=="__main__":
    random_checks()
    for args in [(4,4),(5,15),(9,81)]:
        control(*args)
