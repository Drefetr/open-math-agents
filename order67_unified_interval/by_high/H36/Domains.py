from Incidence import *
from collections import defaultdict
from functools import cache
@cache
def choices():
    # Each (m,c,S,T) specifies one common exterior for every test.
    Z=defaultdict(list)
    for k,x in hist().items():
        a,E,D,e,j=k
        if a==27:continue
        hit=a-min(orders(a,E))+1
        for X in bits(x):
            for m,c,S,T in cases(k,X):
                b=params(k,X,m,c,S,T)
                Z[a,m,j,hit].append((k,X,c,S,T,b))
    return Z

def planes(rows,labels,s,rhs,price,bcharge=0):
    # For each column, bound the price first. Account for every rounding error.
    assert len(price)==len(labels) and all(type(x)==int for x in price)
    assert min(price[s:])>=0
    w=dict(zip(labels,price))
    leak=defaultdict(int)
    for name,d in rows:
        family=name[0]
        v=sum(w.get(k,0)*x for k,x in d.items())-bcharge*d.get("B",0)
        leak[family]=max(leak[family],v)
    mass={'A':62,'I':8,'M':30,'Y':72,'cost':2*36*13*13,'C':435,'edge':435,'full':36}
    assert not set(leak)-set(mass)
    loss=sum(mass[k]*v for k,v in leak.items())
    result=(sum(w[k]*v for k,v in rhs.items() if k!='upper')-loss,
            tuple((k,w[k]) for k in ('D','e','x','S','T','delCost','first','upper') if w[k]))
    from Crosscheck import check
    check(rows,labels,s,rhs,price,bcharge,result)
    return result

def value(test,p):
    init,terms=test
    return init+sum(c*p[k] for k,c in terms)
