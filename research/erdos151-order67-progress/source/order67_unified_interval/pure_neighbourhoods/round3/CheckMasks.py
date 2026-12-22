"""Verify the numeric obstruction masks and the 67-bit control witnesses."""
import csv
from itertools import combinations_with_replacement
from pathlib import Path
from Incidence import EXAMPLES, graph, heavy_control, safe

here=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Enable assertions')


def obstruction(a,q,T,B):
    # Direct check at a proposed B. D is a lower bound on unhit active order.
    left=[v for i,v in enumerate(q) if not T>>i&1]
    k=13-T.bit_count()
    cost=sum(q)-sum(left)
    D=a-cost
    if k==9:
        return D-B>24
    if k==8:
        return D-B>18 or (D-B==18 and D+len(left)>19)
    if k==7:
        return (D>14+max(B-1,0) or (len(left)==2 and
                (D-B>=14 or (D-B==13 and min(left)<=1))))
    if k==6:
        return (D-B>=12 or (D-B==11 and left[0]<=1) or
                (a==25 and B<=1 and cost<14-B))
    return k==5 and (D-B>=10 or (a==25 and B<=1 and cost<18))


def check_table():
    expected={q for q in combinations_with_replacement(range(8),6)
              if sum(max(0,x-4) for x in q)<=12}
    count=0
    with (here/'RootMasks.csv').open() as f:
        for row in csv.DictReader(f):
            q=tuple(map(int,row['q']))
            expected.remove(q)
            assert int(row['maxWeight'])==78-sum(max(0,x-4) for x in q)
            for mode,Q in [('six',q),('pair',q+(2,2))]:
                for a in (25,27,28):
                    b=int(row[f'B{a}{mode}'])
                    T=int(row[f'mask{a}{mode}'])
                    assert 0<T<1<<len(Q) and b>=0
                    if b:
                        assert obstruction(a,Q,T,b-1)
                    # Independently test every subset at the reported bound.
                    assert not any(obstruction(a,Q,U,b) for U in range(1,1<<len(Q)))
                    count+=1
    assert not expected
    print('Verified active-budget entries',count)


def controls():
    models=[graph(row) for row in EXAMPLES]+[heavy_control()[0]]
    count=0
    with (here/'Incidence.csv').open() as f:
        for row in csv.DictReader(f):
            G=models[int(row['example'])-1]
            S=list(map(int,row['six'].split()))
            assert sum(len(G[v]) for v in S)==int(row['weight'])
            U=set(map(int,row['extras'].split()))
            U.update(v for i,v in enumerate(S) if int(row['rootMask'])>>i&1)
            assert all(not (G[x]&U) for x in U)
            W=G[int(row['centre'])].difference(U,*(G[x] for x in U))
            Y={x for x in range(67) if int(row['safeMask'],16)>>x&1}
            assert len(Y)==14 and Y<=W|U and safe(G,Y)
            count+=1
    assert count==334
    print('Verified safe-set witnesses',count)


if __name__=='__main__':
    check_table()
    controls()
