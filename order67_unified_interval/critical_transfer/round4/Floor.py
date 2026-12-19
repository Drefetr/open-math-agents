"""Second, short integer certificate excluding all nine M=108 cases."""
import sys
from pathlib import Path
from Verify import baseline

PRICE = {220:5, 221:6, 222:5, 320:6, 321:8, 322:8,
         330:5, 331:7, 332:7, 333:8, 440:5, 441:5, 442:4, 443:4, 444:4}


def check(small):
    if not __debug__:
        raise RuntimeError("Assertions required")
    cand = {8:[], 9:[]}
    for line in Path(small).read_text().splitlines():
        M,d,*row = map(int,line.split())
        if M!=108:
            continue
        nines = sum(v//1000==1 for v in row)+(d==9)
        large = sum(v>=2000 for v in row)
        cost = 7*large+(17-2*d)*sum(PRICE[v%1000] for v in row if v//1000==9-d)
        cand[d].append((nines,large,cost))
    print("d8,d9,d10,d11,d12,min8,min9,demand,supply")
    cases=baseline(108)
    assert len(cases)==9
    for a,b,c,r,u in cases:
        def least(d):
            return min(w for n,k,w in cand[d] if n<=b and k<=c+r+u)
        x=least(8)
        y=least(9) if b else 0
        demand=a*x+b*y
        supply=7*(10*c+11*r+12*u)
        print(a,b,c,r,u,x,y,demand,supply,sep=",")
        assert demand>supply


if __name__=="__main__":
    check(sys.argv[1])
