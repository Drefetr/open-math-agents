"""Controls for TightOrderRequests.md. All conflicts are intrinsic."""
from itertools import combinations
from cut_rewiring import edge, safe, conflicts, powers, rank


def install(v,g,pair,rows):
    out = g|{pair}
    u = set(v)
    for j,row in enumerate(rows,1):
        out |= {edge(-j,x) for x in row}
        u.add(-j)
    assert not any(all(edge(a,b) in out for a,b in combinations(s,2))
                   for s in combinations(u,4))
    assert conflicts(v,g)|{pair} <= conflicts(u,out)
    return u,out


def pentagon():
    v = set(range(7))
    g = {edge(x,(x+1)%5) for x in range(5)}|{edge(5,6)}
    # Restoring a removed tip would give the wrong status on 56.
    old = g|{edge(5,7),edge(6,7)}
    assert edge(5,6) not in conflicts(v|{7},old)
    assert edge(5,6) in conflicts(v,g)
    labels = edge(0,5)
    j = {1,4,6}
    assert rank(*install(v,g,labels,[j]))==3
    good = safe(v,g)
    assert max(map(len,good))==3
    tops = [t for t in good if len(t)==3 and labels<=t]
    assert len(tops)==2 and all(len(t&{2,3})==1 for t in tops)
    counts = []
    for a in powers(v-labels):
        if any(f<=a for f in g):
            continue
        d = {x for x in j if any(edge(x,y) in g for y in a)}
        special = (j-d)|a
        u,out = install(v,g,labels,[j,special])
        excess = [s for s in safe(u,out) if len(s)==4]
        assert excess
        for s in excess:
            assert -2 in s and not s&a
            t = s&v
            restored = (t if -1 in s else t-d)|labels
            assert restored in good and not restored&a
            assert len(restored)>=3-max(0,len(d)-1)
        if a in [{2},{3}]:
            counts.append(len(excess))
    u,out = install(v,g,labels,[{2,4,6},{1,3,6}])
    patterns = {s-v for s in safe(u,out) if len(s)==4}
    assert patterns=={frozenset({-1}),frozenset({-2})}
    # Positive request 2, requiring 1 and 3, of which only 1 is covered.
    u,out = install(v,g,labels,[j,j])
    for s in safe(u,out):
        if len(s)==4:
            assert ((s&v)-{3})|labels|{2} in tops
    return counts


def split_tips():
    # Label 4 has link 0-1-2-3. Label 5 sees 6.
    v = set(range(7))
    g = {edge(4,x) for x in range(4)}|{edge(x,x+1) for x in range(3)}|{edge(5,6)}
    j = {0,1,2,3,6}
    g |= {edge(7,1),edge(8,2)}
    v |= {7,8}
    u,out = install(v,g,edge(4,5),[(j-{1})|{7},(j-{2})|{8}])
    assert {1,2,-1,-2} in safe(u,out)
    assert {1,2,4} not in safe(v,g)


if __name__=="__main__":
    split_tips()
    print("split blocker and separate vetoes checked",pentagon())
