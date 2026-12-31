"""Controls for CompanionForest.md. Run with assertions enabled."""
from itertools import combinations, product
from cut_rewiring import safe, edge, powers, conflicts
from boundary_forests import matching


def strict(rows):
    return all(len(set().union(*(rows[i] for i in b)))>len(b)
               for b in powers(range(len(rows))) if b)


def forest(rows):
    # Independent existence check by direct choice of labelled pairs.
    def extend(i,parts):
        if i==len(rows):
            return True
        for a,b in combinations(rows[i],2):
            if parts[a]==parts[b]:
                continue
            merged = {x:(parts[a] if y==parts[b] else y) for x,y in parts.items()}
            if extend(i+1,merged):
                return True
        return False
    return extend(0,{x:x for x in set().union(*rows)})


def projections(g,v,labels,y,t,x):
    # Use actual original conflicts. Every label is missing in these tests.
    assert not t&(labels|y)
    common = {z for z in t if any(edge(z,j) in g for j in y)}
    events = [(i,(f-{i})&(common|x)) for i in labels for f in conflicts(v,g)
              if i in f and f-{i}<=t]
    assert all(r for i,r in events)
    count = 0
    for choices in product(*(r for i,r in events)):
        rows = [{z for (a,_),z in zip(events,choices) if a==i} for i in labels]
        assert strict(rows) and forest(rows)
        for point in t:
            assert matching([s-{point} for s in rows])==len(labels)
        count += 1
    return count


def path(n):
    pts = set(range(n))
    labels = set(range(n,2*n-1))
    j = 2*n-1
    v = pts|labels|{j}
    g = {edge(i,j) for i in pts}|{edge(i,i+n//2) for i in range(n//2)}
    g |= {edge(n+i,i+k) for i in range(n-1) for k in (0,1)}
    sets = safe(v,g)
    assert max(map(len,sets))==n
    tops = [s for s in sets if len(s)==n]
    assert labels|{j} in tops and [s for s in tops if j not in s]==[pts]
    assert all(edge(j,i) not in conflicts(v,g) for i in pts)
    return projections(g,v,labels,{j},pts,set())


def mixed():
    # One labelled cone over three disjoint edges, with a common marked
    # companion also seeing the edges. Test the projection lemma locally.
    pts = set(range(6))
    g = {edge(i,i+1) for i in (0,2,4)}|{edge(i,j) for i in pts for j in (6,7)}
    v = pts|{6,7}
    tops = safe(v,g)
    assert max(map(len,tops))==6 and pts in tops
    return projections(g,v,{6},{7},pts,set())


if __name__=="__main__":
    families = list(powers(range(4)))
    for rows in combinations(families,3):
        assert strict(rows)==forest(rows)
    print("path projections",path(4),path(6),"mixed projections",mixed())
