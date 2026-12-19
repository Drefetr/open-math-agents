"""Necessary bare-edge budgets for one common family and a possible extra pair."""
import csv
import sys
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from Incidence import bits, unions

HERE=Path(__file__).resolve().parent
TARGETS=((25,7),(27,11),(28,15))


def tests(a, q, hit):
    """Yield B floor, subset mask. hit is distinct active hits or an upper bound."""
    s=len(q)
    assert s in (6,8) and len(hit)==1<<s
    for T in range(1,1<<s):
        t=T.bit_count()
        d=a-hit[T]
        b=0
        if t==4:
            b=d-24
        elif t==5:
            b=d-18
            if d+s-t>=20:
                b+=1
        elif t==6:
            b=d-14+int(d>=15)
            if s==8:
                # Omitted independent pair at a bare-free base of size 13.
                outside=min(q[i] for i in bits(((1<<s)-1)^T))
                b=max(b,d-13+int(outside<2))
        elif t==7:
            outside=q[(((1<<s)-1)^T).bit_length()-1]
            b=d-11+int(outside<2)
            if a==25:
                w=sum(q)-outside
                if w<14:
                    b=max(b,1 if w==13 else 2)
        elif t==8:
            b=d-9
            if a==25 and sum(q)<18:
                b=max(b,2)
        yield max(0,b),T


def exact(a, columns):
    """One bit per active endpoint. Columns must be an independent pure family."""
    assert all(0<=x<1<<a for x in columns)
    return max(tests(a,[x.bit_count() for x in columns],
                     [u.bit_count() for u in unions(columns)]))


def project(q):
    # No columns supplied: relax distinct hits to the total contact count.
    sums=[0]
    for v in q:
        sums += [v+x for x in sums]
    return [max(tests(a,q,sums)) for a,_ in TARGETS]


def generate(dest):
    counters=Counter()
    with open(dest,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['q','maxWeight']+[f'{field}{a}{case}' for case in ('six','pair')
                   for a,_ in TARGETS for field in ('B','mask')])
        for q in combinations_with_replacement(range(8),6):
            ceiling=sum(min(13,17-v) for v in q)
            if ceiling<66:
                continue
            line=[''.join(map(str,q)),ceiling]
            for case,values in enumerate((q,q+(2,2))):
                checks=project(values)
                for (a,cap),(b,T) in zip(TARGETS,checks):
                    line.extend([b,T])
                    for cutoff in (66,74):
                        if ceiling>=cutoff:
                            for budget in (-1,0,cap):
                                if budget==-1 or b<=budget:
                                    counters[cutoff,a,case,budget]+=1
            w.writerow(line)
    for cutoff in (66,74):
        for a,cap in TARGETS:
            print('weight',cutoff,'a',a,'before/six/pair by B',
                  [(b,counters[cutoff,a,0,-1],counters[cutoff,a,0,b],
                    counters[cutoff,a,1,b]) for b in (0,cap)])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    generate(sys.argv[1] if len(sys.argv)>1 else HERE/'RootMasks.csv')
