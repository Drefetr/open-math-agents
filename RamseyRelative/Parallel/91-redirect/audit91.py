"""Independent control for seven pruned rows on four tops, no common point.
No dependencies. Run python3 -B audit91.py with assertions enabled.
"""
import argparse
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product, chain
from operator import or_

V = range(7)
T = (1,2,4,8)
TOP = 15
def masks(n):
    return tuple(sum(1 << x for x in s) for s in combinations(V,n))

def big_or(xs):
    return reduce(or_,xs,0)

def canonical(h):
    # Order vertices by invariant incidence signatures, then try all
    # permutations within each tied class, taking lexicographic minimum.
    def refine(color):
        return [tuple(sorted(tuple(sorted(color[j] for j in V if e >> j & 1))
                             for e in h if e >> i & 1)) for i in V]
    color=[0]*7
    while True:
        sig=refine(color)
        index={s:i for i,s in enumerate(sorted(set(sig)))}
        new=[index[s] for s in sig]
        if len(set(new))==len(set(color)):
            break
        color=new
    classes=[[i for i in V if new[i]==x] for x in range(len(index))]
    # Permutations of isolated vertices do not affect edge images.
    perms=[permutations(c) if sig[c[0]] else [c] for c in classes]
    def encode(p):
        image=[0]*7
        for j,v in enumerate(chain.from_iterable(p)):
            image[v]=1 << j
        return tuple(sorted(sum(image[v] for v in V if e >> v & 1) for e in h))
    return min(encode(p) for p in product(*perms))

def extend(prev,n):
    next_layer=set()
    for h in prev:
        d=[sum(e >> i & 1 for e in h) for i in V]
        two=big_or(e for e in h if e.bit_count()==3)
        avail=sum(1<<i for i in V if d[i]< (2 if n==3 or two >> i & 1 else 3))
        for e in masks(n):
            if e & avail == e:
                next_layer.add(canonical(h+(e,)))
    return next_layer

def supports():
    # Triple supports force degree at most two on each member, since
    # two other private tops would have to lie outside the triple.
    triples={()}
    while triples:
        layer=triples
        while layer:
            yield from layer
            layer=extend(layer,2)
        triples=extend(triples,3)

def private(A):
    return all(t & ~big_or(A[:i]+A[i+1:]) for i,t in enumerate(A))

def constraints(h):
    # Any quartet with no collision or just one works. With exactly
    # two disjoint collisions, their top labels must cover all four.
    needs=[]
    for q in masks(4):
        inside=[]
        for i,e in enumerate(h):
            s=e&q
            if s.bit_count()>=2:
                inside.append((i,s))
        if not inside or len(inside)==1 and inside[0][1].bit_count()==2:
            return None
        if len(inside)==2 and inside[0][1] & inside[1][1]==0:
            needs.append((inside[0][0],inside[1][0]))
    return needs

def incidence(h):
    return [[j for j,e in enumerate(h) if e>>i&1] for i in V]

def labels(h,needs,full):
    rows=incidence(h)
    degree=[len(r) for r in rows]
    domains=[]
    for e in h:
        hi=min(5-degree[i] for i in V if e>>i&1)
        domains.append([t for t in range(1,15) if e.bit_count()<=t.bit_count()<=hi])
    order=list(range(len(h)))
    tag=[0]*len(h)
    def visit(k):
        if k==len(h):
            yield tuple(tag)
            return
        j=order[k]
        for a in domains[j]:
            # Use the lexicographically least tuple in each orbit under
            # top relabelling and permutations of identical supports.
            # A descending pair of tags on equal supports can be swapped.
            if not full and any(h[i]==h[j] and tag[i] and (tag[i]-a)*(i-j)<0 for i in order[:k]):
                continue
            tag[j]=a
            if all(not tag[x] or not tag[y] or tag[x]|tag[y]==15 for x,y in needs):
                if all(private([tag[i] for i in r if tag[i]]) for r in rows if j in r):
                    # If lower bit u and higher bit v first differ
                    # with u=0,v=1, swapping them reduces the tuple.
                    cols=[tuple(bool(t&p) for t in tag[:k+1]) for p in T]
                    if full or cols==sorted(cols,reverse=True):
                        yield from visit(k+1)
            tag[j]=0
    yield from visit(0)

def free_rows(tags):
    # An inclusion-minimal all-shared transversal in a single top
    # uses at most three points (each has a private top).
    for n in (2,3):
        for js in combinations(range(len(tags)),n):
            a=[tags[j] for j in js]
            if big_or(a)!=TOP or not private(a):
                continue
            for p in T:
                if all(p&t for t in a):
                    yield p,sum(1<<j for j in js)

def spare(h,tags):
    rows=incidence(h)
    free=list(free_rows(tags))
    for p,x in free:
        budget=9-2*x.bit_count()
        near=sum(1<<i for i,a in enumerate(tags) if a&p)
        options=[]
        for row in rows:
            b=sum(1<<i for i in row)
            if not b&x:
                leftover=4-big_or(tags[i] for i in row).bit_count()
                options.append((b&near,min(3,(b&near).bit_count()+leftover)))
        for _,b in free:
            if not b&x:
                options.append((b&near,(b&near).bit_count()))
        for (y,u),(z,v) in combinations(options,2):
            if not y&z and u+v<=budget:
                return True
    return False

def forced(h,tags):
    for i,e in enumerate(h):
        if e.bit_count()!=3:
            continue
        partners=[tags[j] for j,f in enumerate(h) if j!=i and (e&f).bit_count()
                  for _ in range((e&f).bit_count()) if tags[j].bit_count()==3]
        if len(partners)==3 and len(set(partners))<3:
            return True
    return False

def run(full):
    total=Counter()
    residual=Counter()
    for h in supports():
        total['systems']+=1
        req=constraints(h)
        if req is None:
            continue
        total['collision_ok']+=1
        good=False
        for t in labels(h,req,full):
            total['labels']+=1
            good=True
            if spare(h,t):
                continue
            total['residual']+=1
            n=sum(e.bit_count()==3 for e in h)
            key=n,len(h)-n,sum(a.bit_count()!=b.bit_count() for a,b in zip(h,t)),len(set(a for a in t if a.bit_count()==3))
            residual[key]+=1
            if key[2] or not forced(h,t):
                print('unexpected', h,t,key,flush=True)
                raise AssertionError('unresolved')
        if good:
            total['labelled_systems']+=1
    print(total)
    print(residual)
    assert total['systems'] == 951 and total['collision_ok'] == 91
    assert total['labelled_systems'] == 70
    assert total['labels'] == (226380 if full else 6031)
    assert residual == {(4, 1, 0, 3): 96 if full else 4}

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true', help='keep every assignment of top labels')
    run(parser.parse_args().full)
