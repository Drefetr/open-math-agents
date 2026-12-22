"""Audit the integer prices in constraint-major order."""
from collections import defaultdict

def check(rows,labels,s,rhs,price,scale,test):
    assert scale in (0,10**16) and len(set(labels))==len(labels)
    indices=defaultdict(list)
    totals=[0]*len(rows)
    blocks=defaultdict(list)
    for i,(name,col) in enumerate(rows):
        blocks[name[0]].append(i)
        totals[i]=-scale*col.get('B',0)
        for tag,v in col.items():
            if tag!='width' and v:indices[tag].append((i,v))
    args={'D','e','x','S','T','delCost','first','upper'}
    assert (set(rhs)|set(indices)|args)<=set(labels)
    weights={}
    fixed=0
    for j,(label,mult) in enumerate(zip(labels,price,strict=True)):
        assert j<s or mult>=0
        if not mult:continue
        if label in args:weights[label]=mult
        else:fixed+=mult*rhs.get(label,0)
        for i,coefficient in indices[label]:totals[i]+=coefficient*mult
    assert set(blocks)<=set('A I Y M C edge full cost'.split())
    for block,count in [('A',62),('I',8),('Y',72),('M',30),('C',435),
                        ('edge',435),('full',36),('cost',12168)]:
        fixed-=count*max([0]+[totals[i] for i in blocks[block]])
    assert fixed==test[0] and dict(test[1])==weights
