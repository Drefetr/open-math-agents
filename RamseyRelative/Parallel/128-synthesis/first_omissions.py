"""Small structural checks for FirstOmissions.md."""
from itertools import combinations, product
from cut_rewiring import edge, powers
from boundary_forests import matching


def build(m):
    g, t, labels = set(), set(), {}
    def join(x,y):
        g.add(edge(x,y))
    def side(c,d):
        return lambda s,i:(c,d,s,i)

    for c in range(2):
        z = (c,'z')
        t.add(z)
        for d in 'ab':
            v = side(c,d)
            for i in range(1,m+1):
                join(z,v('u',i))
                join(z,v('w',i))
                join(v('w',i),v('u',i))
                t.add(v('w',i))
                if i<m:
                    join(v('l',i),v('r',i))
                    join(v('u',i),v('l',i))
                    join(v('r',i),v('u',i+1))
                    t.add(v('l',i))
                if 1<i<m:
                    join(v('r',i-1),v('p',i))
                    join(v('p',i),v('q',i))
                    join(v('q',i),v('l',i))
                    t.add(v('p',i))
            slot = {v(s,i) for s in 'lr' for i in range(1,m)}
            slot |= {v(s,i) for s in 'pq' for i in range(2,m)}
            port = {v('u',i) for i in range(1,m+1)}
            if m<=4:
                edges = [e for e in g if e<=slot|port]
                for b in powers(slot|port):
                    if not any(e<=b for e in edges):
                        assert len(b)<=2*m-3+bool(b&port)
        for i,j in product(range(1,m+1),repeat=2):
            a,b = (c,'a','u',i),(c,'b','u',j)
            h = (c,'t',i,j)
            x = ('x',i,j)
            labels.setdefault(x,set()).add(h)
            t.add(h)
            join(a,b)
            join(a,h)
            join(b,h)
            join(x,h)
            join((0,'a','u',i),(1,'a','u',j))

    vertices = set().union(*g)
    adj = {x:set() for x in vertices}
    for x,y in g:
        adj[x].add(y)
        adj[y].add(x)
    bad = set()
    for e in g:
        x,y = e
        common = adj[x]&adj[y]
        assert not any(adj[z]&common for z in common)
        if not common:
            bad.add(e)
        for z in common:
            bad.add(e|{z})
    assert not any(f<=t for f in bad)
    assert all(adj[x]==labels[x] for x in labels)
    tops = []
    for c,i,j in product(range(2),range(1,m+1),range(1,m+1)):
        u = t-{(c,'z'),(c,'t',i,j)}
        for d,pos in zip('ab',(i,j)):
            v = side(c,d)
            u.add(v('u',pos))
            for h in range(pos,m):
                u.remove(v('l',h))
                u.add(v('r',h))
            for h in range(pos+1,m):
                u.remove(v('p',h))
                u.add(v('q',h))
        x = ('x',i,j)
        h = (1-c,'t',i,j)
        w = u|{x}
        assert len(w)==len(t)+1
        assert {f for f in bad if f<=w}=={edge(x,h)}
        assert edge(x,h) in bad
        tops.append(w-{h})

    for order in (tops,tops[::-1],tops[::2]+tops[1::2]):
        seen,missing,co,paid = set(),set(),set(),set()
        charged = 0
        for s in order:
            y = s-t-labels.keys()
            new = (t-s)-missing
            fresh = {v for x in labels.keys()-paid for v in labels[x]}&new
            owners = {x for x in s&labels.keys() if labels[x]&fresh}
            first = y-seen
            pairs = {edge(x,v) for x in y&seen for v in (s&t)|(y&seen)
                     if v!=x and edge(x,v) in g and edge(x,v) not in co}
            restored = (s-owners-first)|fresh
            hits = [f for f in bad if f<=restored]
            assert all(len(f&fresh)==1 and f-fresh in pairs for f in hits)
            bill = matching([{f-{v} for f in hits if v in f} for v in fresh])
            assert len(fresh)<=len(owners)+len(first)+bill
            charged += bill
            paid |= s&labels.keys()
            co.update(e for e in g if e<=s)
            seen |= y
            missing |= t-s
        assert len(labels)<=len(seen)+charged
        assert len(seen)<=12*m
        assert len(paid)==m*m
    return len(t),len(tops),len(seen)


if __name__=='__main__':
    for m in (2,3,4,7):
        print('width, base rank, witnesses, extras',m,*build(m))
