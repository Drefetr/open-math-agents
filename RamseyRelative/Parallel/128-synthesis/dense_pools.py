"""Checks for DensePools.md. No Ramsey tables or search for failures."""
from itertools import combinations, product
from random import Random
from cut_rewiring import conflicts, edge, powers, safe

rng = Random(151)
mixed = 0


def control(v,g,labels):
    global mixed
    bad = conflicts(v,g)
    assert not any(e<=labels for e in g)
    assert not any(all(edge(*e) in g for e in combinations(q,2))
                   for q in combinations(v,4))
    caps = safe(v,g)
    C = max(map(len,caps))
    ports = {i:{x for x in v if edge(i,x) in g} for i in labels}
    owner = {x:{i for i in labels if x in ports[i]} for x in v-labels}
    records = []
    for x,owners in owner.items():
        for i,j in combinations(owners,2):
            records.append((edge(i,j),{x}))
    for q in [*g,*(t for t in bad if len(t)==3)]:
        if q & labels:
            continue
        order = sorted(q)
        for assignment in product(*(owner[x] for x in order)):
            if len(set(assignment))==1:
                continue
            if q not in bad and not any(edge(x,i) in bad for x,i in zip(order,assignment)):
                continue
            a,b = rng.choice([(a,b) for a,b in combinations(range(len(q)),2)
                              if assignment[a]!=assignment[b]])
            records.append((edge(assignment[a],assignment[b]),set(q)))
    for b in [1,2]:
        for mode in [0,1]:
            tests = records[:]
            if mode:
                rng.shuffle(tests)
            d,used = set(),{}
            for ij,q in tests:
                if not d&q and used.get(ij,0)<b:
                    used[ij] = used.get(ij,0)+1
                    d.update(q)
            F = {ij for ij,count in used.items() if count==b}
            rows = {i:s-d for i,s in ports.items()}
            for j in powers(labels):
                if not any(e<=j for e in F):
                    u = set().union(*(rows[i] for i in j))
                    assert len(u)==sum(len(rows[i]) for i in j)
                    assert not any(t<=u for t in bad)
                    assert all(edge(x,y) not in g for i in j for x in rows[i]
                               if edge(i,x) in bad for y in u)
            p = len(labels)
            cost = sorted(labels,key=lambda i:len(rows[i]))
            for a in range(1,p//2+1):
                small = cost[:a]
                assert p*p*sum(len(rows[i]) for i in small)<=a*C*(p+2*len(F))
                gone = d|set(small)|set().union(*(rows[i] for i in small))
                assert max(len(t) for t in caps if not t&gone)<=C-a
                # One disjoint pair after returning the cheapest labels.
                for i,j in combinations(cost[a:],2):
                    if edge(i,j) in F:
                        continue
                    keep = v-gone-{i,j}
                    out = {e for e in g if e<=keep}
                    out.add(edge(-1,-2))
                    for site,row in [(-1,rows[i]),(-2,rows[j]),(-3,rows[i]|rows[j])]:
                        out.update(edge(site,x) for x in row & keep)
                    w = keep|{-1,-2,-3}
                    assert len(w)==len(v)-len(gone)+1
                    assert max(map(len,safe(w,out)))<=C-a
                    assert not any(all(edge(*e) in out for e in combinations(q,2))
                                   for q in combinations(w,4))
                    mixed += 1
                    break
    return {len(r) for _,r in records}


if __name__=='__main__':
    # A three-label triangle, with all three contacts supported.
    g = {edge(3,4),edge(4,5),edge(3,5)}
    for i in range(3):
        g.update([edge(i,i+3),edge(i,i+6),edge(i+3,i+6)])
    assert control(set(range(9)),g,{0,1,2})=={3}
    sizes = set()
    for t in range(60):
        v = set(range(10))
        labels = set(range(4))
        g = set()
        for a,b in combinations(v,2):
            if {a,b}<=labels or rng.random()>0.43:
                continue
            common = [x for x in v if edge(a,x) in g and edge(b,x) in g]
            if not any(edge(i,j) in g for i,j in combinations(common,2)):
                g.add(edge(a,b))
        sizes.update(control(v,g,labels))
    assert sizes=={1,2,3} and mixed>0
    print('mixed returns and pentagon replacements',mixed)
    print('61 controls, 244 packings, support sizes',sorted(sizes))
