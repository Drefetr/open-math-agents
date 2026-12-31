"""Structural tests of the array construction. No maximum search on the full graphs."""
from itertools import product
from math import isqrt
from cut_rewiring import edge, powers


def build(m, groups, k):
    g = set()
    def join(x, y):
        g.add(edge(x, y))

    def selector(prefix, d):
        u,l,r,p,q = [[(prefix,s,j) for j in range(d)] for s in 'ulrpq']
        for j in range(d-1):
            join(l[j],r[j])
            join(u[j],l[j])
            join(u[j+1],r[j])
        for j in range(1,d-1):
            join(r[j-1],p[j])
            join(p[j],q[j])
            join(q[j],l[j])
        def fill(i):
            return set(l[:i]+r[i:d-1]+p[1:i+1]+q[i+1:d-1]) - {p[d-1]}
        slots = set(l[:-1]+r[:-1]+p[1:-1]+q[1:-1])
        if d<=4:
            local = [e for e in g if e<=slots|set(u)]
            for a in powers(slots|set(u)):
                if not any(e<=a for e in local):
                    assert len(a)<=2*d-3+bool(a&set(u))
        return u,fill

    expected = set()

    def panel(name,d):
        port,rf = selector((name,'row'),d)
        col,cf = selector((name,'col'),d)
        row = [(name,'a',j) for j in range(d)]
        alt = [(name,'b',j) for j in range(d)]
        for a,b,u in zip(row,alt,port):
            join(a,b)
            join(b,u)
        tips = {}
        for i,j in product(range(d),repeat=2):
            t = tips[i,j] = (name,'t',i,j)
            expected.add(frozenset((row[i],col[j],t)))
            join(row[i],col[j])
            join(row[i],t)
            join(col[j],t)
        def state(i=0,j=None,all_rows=False):
            selected = set(row) if all_rows else {row[i]}|(set(alt)-{alt[i]})
            s = selected|{port[i]}|rf(i)|cf(j or 0)|set(tips.values())
            if j is not None:
                s.remove(tips[i,j])
                s.add(col[j])
            assert len(s)==d*d+5*d-5
            return s
        return row,col,tips,state

    row,col,tips,main = panel('main',m)
    d = max(2,isqrt(m*groups-1)+1)
    aux = [panel(h,d) for h in range(2*k)]
    labels = {('i',i,b) for i in range(m) for b in range(groups)}
    def cell(l):
        return divmod(l[1]*groups+l[2],d)
    def point(l,h):
        return aux[h][2][cell(l)]
    zp = panel('z',d)
    z = {l:zp[2][cell(l)] for l in labels}
    switch,swfill = selector('switch',k+1)
    off,on = 'off','on'
    join(off,on)
    for v in zp[1]:
        join(off,v)
        join(switch[0],v)
    for v in col:
        join(on,v)
    for h in range(k):
        for v in aux[h][1]:
            join(switch[h+1],v)
    for l in labels:
        join(l,z[l])
        join(z[l],row[l[1]])
        for j in range(l[2],m,groups):
            expected.add(frozenset((row[l[1]],col[j],z[l])))
            join(z[l],col[j])
        for h in range(k):
            join(l,point(l,h))
    x = {}
    for i,j in tips:
        l = ('i',i,j%groups)
        v = x[i,j] = ('x',i,j)
        join(v,l)
        join(v,tips[i,j])
        for h in range(k,2*k):
            join(v,point(l,h))

    adj = {v:set() for v in set().union(*g)}
    for a,b in g:
        adj[a].add(b)
        adj[b].add(a)
    bad = set()
    for e in g:
        a,b = e
        common = adj[a]&adj[b]
        assert not any(adj[v]&common for v in common)
        if not common:
            bad.add(e)
        bad.update(e|{v} for v in common)
    assert {f for f in bad if len(f)==3}==expected
    base = main()|zp[3]()|swfill(0)|{off,switch[0]}|set.union(*(p[3]() for p in aux))
    assert len(base)==m*m+5*m-5+(2*k+1)*(d*d+5*d-5)+2*k+1
    assert not any(f<=base for f in bad)
    excluded = base-set(tips.values())
    outside = set()
    records = {}
    for l in labels:
        assert len(adj[l]&base)==k+1
        for v in adj[l]:
            assert edge(v,l) in bad
            active = v in x.values()
            s = main(v[1],v[2]) if active else main(all_rows=v==z[l])
            choice = next((h+1 for h in range(k) if point(l,h)==v),0)
            s.update(swfill(choice)|{switch[choice],on if choice else off})
            s.update(zp[3](*cell(l)) if choice else zp[3]()-{z[l]})
            s.add(l)
            for h,p in enumerate(aux):
                pay = (h<k and v!=point(l,h)) or (h>=k and active)
                s.update(p[3](*cell(l)) if pay else p[3]()-{v})
            w = s|{v}
            assert len(s)==len(base) and v not in s
            assert {f for f in bad if f<=w}=={edge(l,v)}
            assert len(base-s-excluded)<=1
            records[l,v] = s
            outside.update(s-base-labels)
    star = records[('i',0,0),z[('i',0,0)]]
    assert set(row)|set(tips.values())<=star
    assert not set(col)&star
    for (i,j),v in x.items():
        s = records[('i',i,j%groups),v]
        assert s&set(row)=={row[i]} and s&set(col)=={col[j]}
        assert set(tips.values())-s=={tips[i,j]}
        assert len(adj[v]&base)==k+1
        assert not adj[v]&set(x.values())
    assert len(records)==m*m+(k+1)*len(labels)
    assert set(col)<=outside and len(outside)<=10*m+30*k*d
    print('width, rank, labels, witnesses, extras',m,len(base),len(labels),len(records),len(outside))


if __name__=='__main__':
    for args in ((2,1,1),(3,2,2),(5,2,3),(8,3,2)):
        build(*args)
