"""Contact counts and coupling to actual internal degrees at B=5."""
from Exchange import Pure, F, combinations_with_replacement
best={}
for k in (1,2,3):
    for row in combinations_with_replacement(Pure.TYPES,k):
        for keys,cost in Pure.configurations(row):
            assert cost>=0
            for d,b in row:
                best[d,k]=min(best.get((d,k),1000),cost)
for d in Pure.P:
    best[d,4]=d-Pure.P[d]-7
    assert best[d,4]>=0
assert min(best[12,k] for k in range(1,5))>F(29,4)
assert all(best[11,k]>=p for k,p in enumerate([0,F(1,2),F(5,6),F(7,4),F(5,2)]) if k)
for t in range(5):
    pairs9=6-(4-t)*(3-t)//2
    assert 12+pairs9>11+t
for d in (8,9):
    for q in (8,9):
        assert F(Pure.gain(d,((13-q,0),)),13-d)>=F(1,4)
assert Pure.gain(9,((5,1),))>=1
print('n1,n2,n3,n4,remaining,degree11_possible')
for fours in range(3):
    for ones in range(3):
        threes=13+ones-2*fours
        twos=42-ones-threes-fours
        assert ones+2*twos+3*threes+4*fours==97
        rest=43-F(11,4)*threes-F(37,4)*fours
        if rest<0:continue
        inc=sorted([best[11,k] for k,n in enumerate((0,ones,twos,threes,fours)) for _ in range(n)])
        print(ones,twos,threes,fours,rest,int(sum(inc[:2])<=rest+F(fours,4)),sep=',')
