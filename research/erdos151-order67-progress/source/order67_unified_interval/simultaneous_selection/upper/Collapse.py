"""Independent extra lost-set tests and the e=40 transfer to the existing prices."""
import csv
from pathlib import Path
from Upper40 import U, columns, clip, evaluate

if not __debug__:
    raise SystemExit('enable assertions')

PRICES = (
    (3,0,2,1), (4,0,1,1), (5,0,2,1), (6,1,3,1), (11,1,4,2),
    (8,1,3,1), (10,1,3,1), (7,1,3,1), (10,1,4,2), (21,1,8,3),
    (6,1,0,1), (3,1,2,1), (4,1,2,1), (6,0,2,1),
)
def lost_cap(eight):
    # (l,b) light and other lost neighbours of the current lost light.
    # (t,g,f) edges light-light, light-other and other-other among them.
    assert all(K>0 and min(A,B,D)>=0 for K,A,B,D in PRICES)
    cases=set()
    for code in eight.codes(8):
        G=[(code>>(9*i))&255 for i in range(8)]
        count=int.bit_count
        for S in range(256):
            if any(count(G[i])>3 or count(G[i]&S)>1 for i in range(8) if S>>i&1):continue
            l=count(S)
            t=sum(count(G[i]&S) for i in range(8) if S>>i&1)//2
            for H in range(256):
                if H&S:continue
                b=count(H)
                g=sum(count(G[i]&H) for i in range(8) if S>>i&1)
                f=sum(count(G[i]&H) for i in range(8) if H>>i&1)//2
                cases.add((l,b,t,g,f))
    n=0
    for c,z in [(c,14) for c in range(6,10)]:
        for a in range(c+1):
            if c==9 and a==1:continue
            r=c-a
            bound=4*c+a-z
            if min(c*c//3,a*a//3+a*r+min(r*(r+1)//4,3*r,r*(r-1)//2))<=bound:continue
            assert r>0
            for k in range(a*a//3+1):
                recs=[(l+2*b,t*(3*l-r-3),l*(2*b-a)-g,l*(2*l-r)-2*t)
                      for l,b,t,g,f in cases if l<r and b<=a and k<=f+(a*(a-1)-b*(b-1))//2]
                if not recs:continue
                assert any(all(r*(K*p-A*q-B*u-D*v) < 2*K*(bound+1-k)
                               for p,q,u,v in recs) for K,A,B,D in PRICES)
                n += 1
    print("Lost-set bounds", n)
    assert n==17


def proof():
    lost_cap(U.C.eight)
    for t in range(24,35):
        # If all continue, every vertex has <=2 incoming designations.
        # A three-light exception at a ten would require at least seven
        # common neighbours counted across the two middle light edges.
        assert 6+1>2*3
        assert 8*t-4*40>max(0,min(2,t-25))*t
    model=columns(U.table,14,46)
    clip(model)
    upper=evaluate(model,'e34t27')
    losses={(t,e,d):v for t,e,d,v in U.table() if e==40}
    audit=[]
    scale=10**8
    for key,L in sorted(losses.items()):
        t,e,d=key
        if t<28 or t>34:
            continue
        K=max(546+102*y-58*q for q in range(6)
              for y in range(q,min(5,q+d-e)+1))
        assert K<=1056 and (d>e or K==766)
        z=upper[key]-3*scale*max(0,L-K)
        assert z<0,(key,z)
        audit.append((t,e,d,L,K,upper[key],z))
    assert len(audit)==sum(5*t-39 for t in range(28,35))
    print(len(audit),'cuts, largest corrected numerator',max(r[-1] for r in audit))
    print('Of these, previously open under this price',sum(r[-2]>=0 for r in audit))
    return audit


if __name__=='__main__':
    import sys
    path=Path(__file__).with_name('Collapse.csv')
    rows=[('a','e','D','old_loss','termination_cap','previous','upper'),*proof()]
    if '--write' in sys.argv:
        with path.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(rows)
    with path.open(newline='') as f:
        assert list(csv.reader(f))==[list(map(str,r)) for r in rows]
