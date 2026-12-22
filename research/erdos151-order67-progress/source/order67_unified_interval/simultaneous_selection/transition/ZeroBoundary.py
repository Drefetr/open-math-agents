"""Original population requirements when all retained marked edges are internal to A."""
import csv
from collections import defaultdict
import BeforeCompletion as B


def score(b):
    return 58*b-B.S.THETA[b]


def upper(b,h):
    if h<=4:
        return b+h//2
    if h==5:
        return b+3
    return min(10,b+h-2)


def local():
    for b in range(14):
        x=max(0,b-9)
        assert score(b)<=min(526+48*x,534+44*x)
        for h in range(14-b):
            if h==1:
                continue
            u=upper(b,h)
            if b<=5:
                assert u<=10
            else:
                assert score(u)-622<=44*((b>=11)+(b==13))-48*(b<=7)
                gain=max(0,u-9)-x
                assert 0<=gain<=int(h>0 and u>=10)+int((b,h) in [(8,5),(9,4)])
            for n in range(h+1):
                p=h-n
                if p>n and (h<=4 or n<=1):
                    continue
                if b+p>u:
                    assert h>=6 and n==2 and p>=4 and b+p==11 and score(b+p)-score(u)==48


def run():
    local()
    losses=B.losses()
    by_a=defaultdict(list)
    with (B.ROOT/'Open33.csv').open() as src:
        for row in csv.DictReader(src):
            a,e0,d0=(int(row[k]) for k in ('a','e','D'))
            for E in map(int,row['E_values'].split('|')):
                if E<16:  # No14.md
                    continue
                for D in range(E,d0+1):
                    L=losses[a,E,D]
                    for e in range(E,min(e0,D)+1,2):
                        t=min(D-e,d0-D,(d0-e0)//2)
                        c=29*1336-L+29*(2*D-e)-48*t-522*a-622*33-574*(34-a)
                        by_a[a].append(c)
    scores=[min(by_a[a]) for a in range(24,35)]
    required=[66-min((-c)//48,(-c)//44) for c in scores]
    assert scores==[-20,-80,-28,24,76,128,180,232,342,394,446]
    assert required==[66,65,66,67,68,69,71,72,74,75,77]
    print('Score lower bounds',*scores)
    print('High excess requirements',*required)


if __name__=='__main__':
    run()
