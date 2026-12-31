"""Exact finite tests of JointSeparation.md. No search over Ramsey orders."""
from fractions import Fraction as F
from itertools import combinations, product
from cut_rewiring import edge, conflicts, powers, safe


def audit(g, base, xset, request, laws):
    bad = conflicts(base|xset, g)
    choices = safe(base|xset, g)
    assert base in choices
    assert all((base-request[x])|{x} in choices for x in xset)
    events = {}
    for t in base:
        assert sum(p for p,_ in laws[t])==1
        assert all(u<=xset for _,u in laws[t])
    marginals = {}
    for x in xset:
        z = F(1)
        for t in request[x]:
            z *= sum(p for p,u in laws[t] if x in u)/2
        assert z>0
        marginals[x] = z
    rho = min(marginals.values())
    outsider = {e for e in g if e<=xset}
    def split(e):
        a,b = e
        return any(all(not e<=u for p,u in laws[t] if p)
                   for t in request[a]&request[b])
    free = {e for e in outsider if not set.intersection(*(request[x] for x in e))}
    pending = {e for e in outsider-free if not split(e)}
    residual = {e for e in pending if e in bad or any(e|{t} in bad
                for t in base-set.union(*(request[x] for x in e)))}
    triples = {f for f in bad if f<=xset and len(f)==3 and
               all(frozenset(e) in pending for e in combinations(f,2))}
    order, bill, edges = F(0),F(0),F(0)
    options = {t:[(F(1,2),False,set())]+[(p/2,True,u) for p,u in laws[t]] for t in base}
    for picks in product(*(options[t] for t in sorted(base))):
        deleted = set()
        live = set(xset)
        prob = F(1)
        for t,(p,ok,u) in zip(sorted(base),picks):
            if ok:
                deleted.add(t)
            prob *= p
            live -= {x for x in xset if t in request[x] and (not ok or x not in u)}
        for sel in powers(live):
            mass = prob
            for x in live:
                p = rho/marginals[x]
                mass *= p if x in sel else 1-p
            if mass==0:
                continue
            kept = {e for e in free|residual if e<=sel}
            for f in triples:
                if f<=sel:
                    kept.add(frozenset(sorted(f)[:2]))
            assert not any(split(e) for e in outsider if e<=sel)
            for a in powers(sel):
                if not any(e<=a for e in kept):
                    assert (base-deleted)|a in choices
            order += mass*len(sel)
            edges += mass*len(kept)
            bill += mass*len(deleted)
    assert order==rho*len(xset) and bill==F(len(base),2)
    assert edges<=len(free)*rho**2+len(residual)+len(triples)
    return len(free),len(residual),len(triples),sum(split(e) for e in outsider)


def check_masks():
    x = {0,1,2}
    t = {3,4,5}
    tri = {edge(i,j) for i,j in combinations(x,2)}
    # Every side of the outside triangle has a different common requested tip.
    requests = {0:{3,4},1:{3,5},2:{4,5}}
    g = tri|{edge(i,j) for i in x for j in requests[i]}
    states = set()
    for bits in product((0,1),repeat=3):
        laws = {}
        for j,b in zip(sorted(t),bits):
            a,c = sorted(i for i in x if j in requests[i])
            laws[j] = [(F(1,3),{a}),(F(2,3),{c})] if b else [(F(1),{a,c})]
        states.add(audit(g,t,x,requests,laws))
    assert (0,0,1,0) in states and (0,0,0,1) in states
    # A retained second tip and a free pair. Both users request two common
    # points, but only one mask need separate them.
    g = {edge(i,j) for i in (0,1) for j in t}|{edge(0,1),edge(1,2)}
    requests = {0:{3,4},1:{3,4},2:set()}
    laws = {j:[(F(1),{0,1})] for j in t}
    assert audit(g,t,x,requests,laws)==(1,1,0,0)
    laws[4] = [(F(1,4),{0}),(F(3,4),{1})]
    assert audit(g,t,x,requests,laws)==(1,0,0,1)
    return states


def control(b,copies):
    # Five-cycle blow-up. The general proof allows any triangle-free base
    # without isolates, with the large examples supplied probabilistically.
    labels = list(product(range(5),range(copies)))
    bits = [(v>>j)&1 for v in range(5) for j in range(b)]
    x = set(range(len(labels)))
    g = {edge(i,j) for i,j in combinations(x,2) if (labels[i][0]-labels[j][0])%5 in (1,4)}
    pairs = g.copy()
    t = {('c',j) for j in range(b)}|{('z',)}
    requests = {}
    for i,(v,_) in enumerate(labels):
        private = {('p',i,0),('p',i,1)}
        t |= private
        g.add(frozenset(private))
        g.update(edge(i,u) for u in private|{('z',)})
        requests[i] = {('p',i,0)}
        for j in range(b):
            center = ('c',j)
            requests[i].add(center)
            g.add(edge(center,i))
            for side in range(2):
                leaf = ('l',v,j,side)
                t.add(leaf)
                g.update([edge(i,leaf),edge(center,leaf)])
    adj = {i:set() for i in t|x}
    for i,j in g:
        adj[i].add(j)
        adj[j].add(i)
    for i,j in g:
        common = adj[i]&adj[j]
        assert common and not any(adj[u]&common for u in common)
        if i in t and j in t:
            assert common.isdisjoint(t)
    for i in x:
        keep = t-requests[i]
        assert not any(e<=keep&adj[i] for e in g)
        assert len({e for e in g if e<=t&adj[i]})==2*b+1
    assigned = set()
    for i,j in pairs:
        pos = next(a for a in range(b) if bits[labels[i][0]*b+a]!=bits[labels[j][0]*b+a])
        assert ('c',pos) in requests[i]&requests[j]
        assigned.add(edge(i,j))
    assert assigned==pairs
    return len(t),len(pairs)


if __name__=='__main__':
    print('projection types',sorted(check_masks()))
    print('base sizes and assigned pairs',[control(b,c) for b,c in ((3,2),(5,4),(8,6))])
