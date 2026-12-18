"""Rebuild the entire Middle table, including the restart. No upstream code imported."""
from model import triples, floor
from deletion import ceil

# Order67Middle.py PRICES, scale 10^5, used here only as candidate multipliers.
PRICES = [
    (1413, 10217, 0, 0, 37283, 22887, 24287),
    (0, 0, 3846, 0, 0, 50000, 0),
    (108, 1236, 3112, 2983, 8574, 38369, 5622),
    (0, 0, 3846, 0, 0, 42308, 0),
    (1033, 7472, 1033, 0, 27266, 31394, 18606),
    (1049, 8616, 0, 6698, 40559, 42108, 5794),
    (37, 0, 3342, 3407, 6214, 45866, 4134),
    (0, 0, 3614, 3016, 3016, 40379, 2393),
    (1266, 9569, 0, 2711, 38609, 23126, 24343),
    (924, 7105, 924, 2748, 29668, 31011, 18989),
    (1033, 8544, 0, 6998, 40706, 43534, 4401),
]
from itertools import product


def local(b,h,k):
    w, x, e = 2*b+h, max(0,b-9), max(0,k-8)
    L = floor(b,h,k,False)
    active = int(k>0)
    v = 2*b*x + active*(16*b+(w-4)*k+20*(h-k)-L)
    assert v+11*e <= 6*active+26*x
    if active and w<16:
        assert v+13*e <= 6
    return (active*2+int(b>=6), x, (
        2*b*(b+h-1)+h*(h-4)-L,
        h-k-5*int(h>0 and not active)-5*int(h==5),
        v, 5*(h-k)*int(h>=8)-{5:5,6:4,7:1}.get(h,0),w,e,active*(5-b)))


def verify():
    data = [local(*v) for v in triples()]
    assert len(set(triples())) == len(data) == 108
    cuts = []
    for price in PRICES:
        assert len(price)==7 and min(price)>=0
        minima = [min(100000*x-sum(a*b for a,b in zip(row,price))
                      for g,x,row in data if g==i) for i in range(3)]
        cuts.append((*minima,*price[-3:]))

    def bound(H,m,a,j,restart=False):
        def excess(p):
            if p==0 and restart:
                return 30
            return 2*ceil(max(8,m+8+9*(j-1-p)-(a-p)),2)
        e = excess(0)
        cheap = ceil(11*e-6*a,26)
        if j==6:
            return cheap
        results = []
        for D in range(e,5*a+1):
            W = 4*(0,312,299,285,272,258)[j]
            for p in range(j):
                size = m+j-1-p if p else a
                u = 16 if restart and p==0 else 18-(2*D+10*p-excess(p))//size
                W += 2*u
            results.append(max(l*(67-H-a)+h*H+t*a+v*W+c*e+d*D for l,h,t,v,c,d in cuts))
        return max(cheap,ceil(min(results),100000))

    for m,expected in [(22,[5,5,6,6,7,6,6,6,7,7,6,6,7,8]),
                       (24,[6,6,7,7,8,7,7,7,8,8,9,9,16,20])]:
        table = []
        for H in range(30,44):
            row = [min(bound(H,m,a,j) for a in range(m+j-1,68-H))
                   for j in range(1,min(6,68-H-m)+1)]
            table.append(min(row))
            if min(row)==5:
                assert H<=31 and m==22 and [i+1 for i,x in enumerate(row) if x<=5]==[5]
        print('Middle',m,table)
        assert table==expected
    assert max(sum(2*(9+x)*x for x in xs)
               for xs in product(range(5),repeat=5) if sum(xs)==5)==124
    restart = {}
    for H in [30,31]:
        for a in range(26,68-H):
            for e in range(8,5*a+1,2):
                if a+e>=66 and 11*e<=6*a+124:
                    assert a+e<68 and e==30 and 6*a+124-11*e<2*e
                    restart[H,a]=[bound(H,22,a,j,True) for j in range(1,5)]
    assert restart=={(30,36):[38,29,20,11],(30,37):[41,32,21,13],(31,36):[40,31,20,11]}
    print('Middle restart',restart)


if __name__=='__main__':
    verify()
