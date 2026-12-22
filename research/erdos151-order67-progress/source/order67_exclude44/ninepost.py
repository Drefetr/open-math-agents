from ninefilter import *
from ninepair import pairs
def extend(t,y,x):
    a=graph(t)
    for m in (y,x):
        h={j for j in range(len(a)) if m>>j&1}
        for j in h:a[j].add(len(a))
        a.append(h)
    return a
if __name__=='__main__':
    ok={}
    for l in sys.stdin:
        t,y,x=map(int,l.split())
        if t not in ok:ok[t]=pairs(graph(t),read(Path(sys.argv[1])/str(t)))
        if not ok[t]:continue
        a=extend(t,y,x)
        if good(a):print(t,y,x)
