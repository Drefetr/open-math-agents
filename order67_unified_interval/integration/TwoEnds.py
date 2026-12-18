"""Endpoint objective minima on the regenerated catalogues, not graph witnesses."""
import csv
import gzip
from collections import Counter
from Pair33 import BASE


def data(name):
    with gzip.open(BASE/name,'rt') as f:
        for row in csv.DictReader(f):
            yield {k:int(x) for k,x in row.items()}


def record(table,key,value):
    table[key]=min(value,table.get(key,value))


def check():
    cuts={}
    hits=set()
    for row in data('Latest.csv.gz'):
        if row['H']!=42:continue
        assert row['r']==0 and row['a']==25
        E=row['E']
        record(cuts,E,row['X'])
        if row['X']==62+E:hits.add((E,row['e'],row['D']))
    assert cuts==dict(zip(range(16,29,2),(79,81,83,85,87,88,91)))
    assert hits=={(26,26,d) for d in range(26,30)}|{(26,28,28)}
    single=[{},{}]
    paired={}
    count=Counter()
    equality=set()
    for v in data('Transport.csv.gz'):
        a,E,n=v['a'],v['E'],v['support']
        total=s=0
        for j,(h,d,x) in enumerate([('H','D','minX'),('reverseH','reverseD','reverseMinX')]):
            H,D,X=v[h],v[d],v[x]
            r=67-H-a
            assert 0<=r<=n<=2 and 26<=a<=32
            if H==34:
                assert n==r and X>=86
            record(single[j],r,X-E)
            if 2*(X-E)==124+7*r:
                equality.add((H,a,E,D,n))
            total+=X-E
            s+=r
        record(paired,s,total)
        count[s]+=1
    assert single[0]==single[1]=={0:62,1:66,2:69}
    assert equality=={(40,27,18,d,0) for d in range(18,22)}|{(37,28,16,25,2)}
    assert paired==dict(enumerate([124,130,132,136,138]))
    assert count==dict(enumerate([160656,10070,5085,8,4]))
    print('42-high floors',cuts)
    print('X-E by r',single[0],'paired sum by total inactive',paired)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    check()
