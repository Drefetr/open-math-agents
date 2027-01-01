"""Small finite accounting checks. No asymptotic constants are inferred."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def subsets(v):
    return [frozenset(s) for j in range(len(v)+1) for s in combinations(v,j)]


def colour_check(n, edges):
    points = frozenset(range(n))
    def clique(s):
        return all(frozenset(e) in edges for e in combinations(s,2))
    if any(clique(s) for s in combinations(points,4)):
        return 0,0,0
    triangles = {s for s in subsets(points) if len(s)==3 and clique(s)}
    forbidden = triangles|{e for e in edges if not any(e<=s for s in triangles)}
    safe = {s for s in subsets(points) if not any(e<=s for e in forbidden)}
    c = max(map(len,safe))
    tested = insoluble = marked = 0
    for bank in safe:
        if len(bank)!=c:
            continue
        spare = set(bank)
        labels = set()
        for x in sorted(points-bank):
            blocks = [e-{x} for e in forbidden if x in e and e-{x}<=spare]
            pair = next(((a,b) for a,b in combinations(blocks,2) if not a&b),None)
            if pair:
                labels.add(x)
                spare -= pair[0]|pair[1]
                marked += any(len(p)==2 for p in pair)
        if not labels:
            continue
        prices = {y:min(len(z) for z in subsets(bank) if (bank-z)|y in safe)
                  for y in subsets(labels) if y in safe}
        assert all(prices[y]>=2*len(y) for y in prices)
        for keep in subsets(points-bank):
            count = 0
            for first in subsets(keep):
                second = keep-first
                if first not in safe or second not in safe:
                    continue
                vals = [prices[v&labels]-len(v&labels)-(c-len(v))
                        for v in (first,second)]
                bill = 2*len(keep&labels)+len(keep-labels)-2*c
                assert sum(vals)>=bill and 2*max(vals)>=bill
                count += 1
            tested += count
            insoluble += count==0
    return tested,insoluble,marked


def sampling_round():
    # Users 0..5 induce a star plus an edge in one triangle-free link.
    # Scaled parameters exercise the conditional estimates, not the
    # final large-C absorption of the error term.
    edges = [(0,i) for i in (1,2,3)]+[(4,5),(1,6),(4,6)]
    w = [Q(i) for i in (1,3,3,4,1,1,2)]
    s,c = 4,16
    total = sum(w[:6])
    p = max(Q(1,4),total/(2*c))
    classes = [{1,2,3}]
    rest = {0,4,5}
    assert sum(w[i] for i in classes[0])>total/s
    assert all(sum(w[j] for j in rest if (i,j) in edges or (j,i) in edges)
               <=total/s for i in rest)
    choices = [(rest,p/2)]+[(a,p/(2*s)) for a in classes]
    choices.append((set(),1-sum(prob for _,prob in choices)))
    mean = [Q(0)]*len(w)
    def cost(u):
        return 2*sum(u[i]*u[j] for i,j in edges)
    edge_mean = Q(0)
    for group,prob in choices:
        v = [w[i] if i==6 else w[i]/prob if i in group else Q(0)
             for i in range(len(w))]
        mean = [a+prob*b for a,b in zip(mean,v)]
        edge_mean += prob*cost(v)
    assert mean==w and edge_mean<=cost(w)+2*c*total/2
    # Verify final independent sampling including diagonal-free degree sum.
    scale = 16
    order = degree = Q(0)
    for bits in product((0,1),repeat=len(w)):
        prob = Q(1)
        for b,z in zip(bits,w):
            prob *= z/scale if b else 1-z/scale
        order += prob*sum(bits)
        degree += prob*cost(bits)
    assert order==sum(w)/scale and degree==cost(w)/scale**2


if __name__=="__main__":
    sampling_round()
    rng = Random(151)
    graphs = [(8,{frozenset((i,j)) for i in (0,1) for j in range(2+3*i,5+3*i)})]
    for _ in range(60):
        graphs.append((8,{frozenset(e) for e in combinations(range(8),2)
                          if rng.random()<.43}))
    stats = [colour_check(n,edges) for n,edges in graphs]
    totals = list(map(sum,zip(*stats)))
    # Two private leaves per ring vertex give a maximum reference bank
    # and two private bare blockers per label, leaving the odd ring.
    control = {frozenset((i,(i+1)%5)) for i in range(5)}
    control |= {frozenset((i,5+2*i+j)) for i in range(5) for j in range(2)}
    extra = colour_check(15,control)
    totals = [a+b for a,b in zip(totals,extra)]
    assert all(totals)
    # The leaves preserve rank after removing a non-two-colourable pentagon.
    ring = {frozenset((i,(i+1)%5)) for i in range(5)}
    edges = ring|{frozenset((i,i+5)) for i in range(5)}
    def safe(s):
        return all(not e<=s for e in edges)
    assert max(len(s) for s in subsets(range(10)) if safe(s))==5
    assert safe(set(range(5,10)))
    assert not any(safe(s) and safe(set(range(5))-s) for s in subsets(range(5)))
    print("Recolourings, insoluble restrictions, triangle reservations:",totals)
