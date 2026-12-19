"""Propagate the individual witness floors along actual support losses."""
from functools import cache
from collections import Counter
from itertools import combinations
from Pair5 import HERE, ROOT, read, save, decode
from Decide import V5, size

if not __debug__:
    raise RuntimeError('Enable assertions')


@cache
def floor(a,j,use26):
    assert 25<=a<=33 and j>=1
    # F on one witness. A nonspanning witness would cost at least 18+8.
    if j==1:
        return 20 if 29<=a<=31 or (use26 and a==26) else 18
    # No proper witness can survive any active deletion on this support.
    if a==25 or (use26 and a==26):
        return None
    bounds=[]
    for s in range(1,a-24):
        v=floor(a-s,j-1,use26)
        if v is not None:
            drop=8*s-2*(s*s//3)
            assert drop>=8
            bounds.append(drop+v)
    return min(bounds,default=None)


def chains(a,j,use26):
    # Independent evaluation on every decreasing sequence, written backwards.
    values=[]
    for rest in combinations(range(25,a),j-1):
        seq=(*rest,a)
        if use26 and 26 in seq[1:]:
            continue
        value=20 if seq[0] in ((26,29,30,31) if use26 else (29,30,31)) else 18
        for lo,hi in zip(seq,seq[1:]):
            parts=[(hi-lo+i)//3 for i in range(3)]
            assert sum(parts)==hi-lo
            value+=8*(hi-lo)-2*sum(u*v for u,v in combinations(parts,2))
        values.append(value)
    return min(values,default=None)


def rejected(key,use26):
    h,a,E,D,e,j=key
    if h==42:
        return False
    assert 34<=h<=41
    f=floor(a,j,use26)
    return f is None or E<f


def evaluate():
    base={r[:6]:r.retained_Xmask for r in read(V5/'Records.csv.gz') if r.retained_Xmask}
    assert size(base)==(5686,355,34689,422877)
    old={}
    for r in read(HERE/'RecordCuts.csv'):
        k=r[:6]
        assert k not in old and base[k]==decode(r.input_Xmask) and not decode(r.retained_Xmask)
        old[k]=r.certificate
    assert len(old)==6134
    independent=old.copy()
    extra={}
    for k in sorted(base):
        if rejected(k,False):
            assert rejected(k,True)
            if k not in old:
                assert k[5]>1
                independent[k]='Concurrent.md/Greedy'
        elif rejected(k,True) and k not in old:
            extra[k]='Concurrent.md/Greedy26'
    for filename,changes in [('GreedyCuts.csv',independent),('Greedy26.csv',extra)]:
        save(filename,'H a E D e j input_Xmask retained_Xmask certificate',
             ((*k,base[k],0,changes[k]) for k in sorted(changes)))
        print(filename,size({k:base[k] for k in changes}),Counter(changes.values()))
    assert set(independent).isdisjoint(extra)
    independent_only={k:x for k,x in base.items() if k not in independent}
    assert {k for k in independent if k[0]==34}=={k for k in old if k[0]==34}
    print('Independent remainder',size(independent_only))
    for a in range(25,34):
        for j in range(1,11):
            for flag in (False,True):
                assert chains(a,j,flag)==floor(a,j,flag)
        print(a,*[[floor(a,j,t) for j in range(1,7)] for t in [False,True]])


if __name__=='__main__':
    evaluate()
