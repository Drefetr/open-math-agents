"""Exact exponential-race and cut checks for TipTiming.md."""
from fractions import Fraction as F
from itertools import permutations, combinations
from cut_rewiring import edge, powers, conflicts, safe


def audit(base, triangles, records, weights):
    g = {edge(i,j) for t in triangles for i,j in combinations(t,2)}
    v = set().union(*g)
    bad = conflicts(v,g)
    choices = safe(v,g)
    assert base in choices and len(base)==max(map(len,choices))
    assert all(s in choices and len(s)==len(base) for s in records)
    assert not any(all(edge(i,j) in g for i,j in combinations(a,2))
                   for a in combinations(v,4))
    y = set.union(*records)-base
    d = base-set.intersection(*records)
    arcs = {(t,f-{t}) for t in d for f in bad if t in f and len(f)==3
            and f&y and any(f-{t}<=s for s in records)}
    pairs = {p for t,p in arcs}
    c = dict.fromkeys(arcs,F(0))
    b = dict.fromkeys(pairs,F(0))
    for order in permutations(range(len(records))):
        prob,left = F(1),sum(weights)
        for i in order:
            prob *= F(weights[i],left)
            left -= weights[i]
        history = [records[i] for i in order]
        seen = {x:next(i for i,s in enumerate(history) if x in s) for x in y}
        for t,p in arcs:
            first = next(i for i,s in enumerate(history) if t not in s)
            if p<=history[first] and all(seen[x]<first for x in p&y):
                c[t,p] += prob
        for p in pairs:
            together = next(i for i,s in enumerate(history) if p<=s)
            if all(seen[x]<together for x in p&y):
                b[p] += prob
    def mass(test):
        return sum(w for w,s in zip(weights,records) if test(s))
    for t,p in arcs:
        joint = mass(lambda s:p<=s)
        expected = sum(F((-1)**len(u)*joint,mass(lambda s:t not in s or s&u))
                       for u in powers(p&y))
        assert c[t,p]==expected
    for p in pairs:
        joint = mass(lambda s:p<=s)
        calc = 1-sum(F(joint,mass(lambda s:x in s)) for x in p&y)
        if p<=y:
            calc += F(joint,mass(lambda s:s&p))
        assert b[p]==calc
    cut = min(sum(b[p] for p in subset)+
              sum(min(1,sum(c[z,p] for z,p in arcs if z==t and p not in subset))
                  for t in d) for subset in powers(pairs))
    assert max(0,len(d)-len(y))<=cut<=sum(b.values())
    return sum(b.values()),cut


if __name__=='__main__':
    for scale in (1,3,100):
        result = audit(set('twvz'),['twy','tvx','xyz'],
                       list(map(set,['tvzy','wvzy','wvzx','twzx'])),[scale,1,1,scale])
        print('outer mass, live pairs, cut',scale,*result)
        assert result==(2,2*F(1,scale+1)+F(scale,scale+2))
    for weights in ([1,1,1],[1,2,4]):
        print('two extras',audit(set('0123'),['045','145','124','135'],
              list(map(set,['0234','0235','2345'])),weights))
