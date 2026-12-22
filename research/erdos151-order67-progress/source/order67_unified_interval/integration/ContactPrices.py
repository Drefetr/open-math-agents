"""Integer replay of the strengthened active coverage projection."""
from itertools import combinations_with_replacement
from pathlib import Path
import csv
from hashlib import sha256


def floor(a,U,V,d):
    z,row={8:(17,(21,27)),9:(13,(18,26,30)),10:(8,(24,30,33,35)),
           11:(5,(22,26)),12:(2,()),13:(0,())}[d]
    def cost(i):
        q=67-a-z+i
        cap=row[i] if i<len(row) else d*min(5,14-d)
        return U*max(q,2*q-cap)+V*q
    return min(map(cost,range(z+1)))


def verify(row):
    a,U,V,*prices,R,g,t,s,c=row
    assert 24<=a<=34 and len(prices)==5 and min(U,V,R,g,t,s)>=0 and t>0
    p=dict(zip(range(8,13),prices))
    L={d:floor(a,U,V,d) for d in range(8,14)}
    count=0
    for k in range(6):
        for ds in combinations_with_replacement(p,k):
            D=sum(ds)
            for j in range(k+1):
                count+=1
                T=sum(p[d] for d in ds) + g*j - R
                cap=a-k+(j if j>=2 else 0)
                m0=sum(ds[:j])
                def saved(eta):
                    return 5*V*eta+2*V*max(0,m0-2*eta)+5*U*max(0,D-2*cap)
                if k==2 and j<2:
                    x,y=ds
                    if a==24 and y>=10:
                        assert 5*T<=saved(2),(row,ds,j,T)
                    else:
                        # Compare zero overlap separately. Each 13-d divides 60.
                        pay=sum(max(0,L[d+1]-L[d]-(U+V)*(13-v))*(60//(13-d))
                                for d,v in ((x,y),(y,x)))
                        assert 60*T<=12*saved(0)+pay,(row,ds,j,T)
                        assert 5*T<=saved(1),(row,ds,j,T)
                else:
                    assert 5*T<=saved(max(0,D-cap)),(row,ds,j,T)
    for d in p:
        assert p[d]+g<=V*d and 6*(p[d]+g)-R<=V*(6*d-a)
    for d in range(8,14):
        w=(U+V)*d-p.get(d,0)
        for loss in range(14-d):
            assert (13-d-loss)*w+t*(d-8)+s*loss<=L[d]+c
    return count


def cuts():
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    source=Path(__file__).with_suffix(".csv")
    assert sha256(source.read_text().encode()).hexdigest()=="389a67743f00f286f433708bd4954e74f5f689adfd41b422b8e0ad97b11e9954"
    table={a:[] for a in range(24,35)}
    count=0
    with source.open() as f:
        reader=csv.reader(f)
        assert next(reader)=='a U V p8 p9 p10 p11 p12 R g t s c'.split()
        for line in reader:
            row=list(map(int,line))
            count+=verify(row)
            a,*_,R,g,t,s,c=row
            table[a].append((t,s,g,c*a+R*(67-a)))
    assert count==255192 and sum(map(len,table.values()))==196
    return count,table


if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    n,data=cuts()
    print(n,'local tests across',sum(map(len,data.values())),'prices')
    for a,terms in data.items():
        if terms:
            print(a,'Z limits with zero slack and m=0,10,20,30',
                  [2*min((M-g*m)//(2*t) for t,s,g,M in terms) for m in range(0,31,10)])
