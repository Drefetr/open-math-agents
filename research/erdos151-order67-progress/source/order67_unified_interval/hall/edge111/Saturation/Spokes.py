"""Additional charges at Z=28, B=3, u=0. Reuse the exact payment function."""
from Slack import types, price, Cap
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from AuditCap import payment, SCALE


def fee(d,b):
    return (0,F(27,2),60,90)[b]/F(13-d)


def expense(row, selected):
    k=len(row)
    cells=[s for s in range(1,1<<k) if s.bit_count()>=2]
    for counts in product(*(range(9 if m.bit_count()==2 else 3) for m in cells)):
        loss=sum((2*m.bit_count()-3)*x for m,x in zip(cells,counts))
        if loss>=9:
            continue
        single=[d-sum(x for m,x in zip(cells,counts) if m>>i&1)
                for i,(d,b) in enumerate(row)]
        if min(single)<0 or sum(single)+sum(counts)>25-k:
            continue
        h={(i,j):sum(x for m,x in zip(cells,counts) if m>>i&1 and m>>j&1)
           for i in range(k) for j in range(k) if i!=j}
        choices=[]
        for i,(d,b) in enumerate(row):
            ones=[j for j in range(k) if i!=j and h[i,j]==1]
            limit=len(ones) if b and k==3 and counts[-1] else min(b,len(ones))
            choices.append([S for t in range(limit+1) for S in combinations(ones,t)])
        for blocked in product(*choices):
            cost=F(30*loss+60-78*(k==3))-sum(price(*v) for v in row)
            for i,(d,_) in enumerate(row):
                partners=[]
                for j,(p,b) in enumerate(row):
                    if i==j:
                        continue
                    w=h[i,j]
                    if i in blocked[j]:
                        w=2
                    elif w==2 and b>1:
                        w=3
                    partners.append((p,w))
                value=F(payment(d,tuple(partners)),SCALE)
                cost+=value*(F(4,3) if selected>>i&1 else 1)
            yield cost,counts,blocked


for d,b in types:
    assert 18*d-price(d,b)-102-fee(d,b)>3 or (d,b)==(9,0)
    assert price(d,b)+fee(d,b)<=60
    assert 60-price(d,b)>=fee(d,b)
    assert fee(d,b)<=30*d-price(d,b)-210+F(11,2)*b
for k in range(4,14):
    assert 210*k-690-78>=3*F(11,2)+k*F(5,2)
assert 30*9+60-3*60-78>3*F(5,2)
for k in (2,3):
    exceptional=checked=0
    for row in combinations_with_replacement(types,k):
        if sum(b for d,b in row)>3:
            continue
        for T in range(1<<k):
            if any(row[i]!=(9,0) for i in range(k) if T>>i&1):
                continue
            bonus=F(5,2)*T.bit_count()
            target=bonus+sum(fee(*v) for v in row)
            for value,cells,blocked in expense(row,T):
                checked+=1
                if value>=target:
                    continue
                assert row==((9,0),(9,1),(9,1))
                assert cells==(2,2,1,0) and blocked==((),(2,),(1,))
                assert value>=bonus
                exceptional+=1
    print('arity, cases, exceptions',k,checked,exceptional)
