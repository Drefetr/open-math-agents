"""Independent arithmetic, graph and host checks for Bridge.md. No solver."""
import ast
from itertools import combinations
from pathlib import Path
import sys

p = Path(sys.argv[1])
assert __debug__


def literal(path, name):
    tree = ast.parse((p/path).read_text())
    values = [ast.literal_eval(s.value) for s in ast.walk(tree)
              if isinstance(s, ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in s.targets)
              and isinstance(s.value,(ast.List,ast.Tuple)) and len(s.value.elts)>=27]
    assert len(values)==1
    return values[0]


def graph(n, edges):
    adj = [0]*n
    for x,y in edges:
        assert x!=y
        adj[x] |= 1<<y
        adj[y] |= 1<<x
    return adj


def layers(m, aa, bb, ab):
    return graph(2*m, ((i+a*m, (i+d)%m+b*m) for i in range(m)
                       for a,b,ds in [(0,0,aa),(1,1,bb),(0,1,ab)] for d in ds))


def circ(m, steps):
    return graph(m, ((i,(i+d)%m) for i in range(m) for d in steps))


def audit(adj, rank):
    n = len(adj)
    assert all(x>>n==0 and x>=0 and not x>>i&1 for i,x in enumerate(adj))
    for i,x in enumerate(adj):
        for j,y in enumerate(adj):
            assert x>>j&1==y>>i&1
            if x>>j&1:
                assert not x&y
    # List every independent set of size >= rank. Greedy cliques in
    # the available graph bound the number of further choices.
    count = 0
    def visit(avail, size):
        nonlocal count
        if size==rank:
            assert not avail
            count += 1
            return
        order = []
        todo = avail
        blocks = 0
        while todo:
            blocks += 1
            choices = todo
            while choices:
                u = choices & -choices
                order.append((u,blocks))
                todo ^= u
                choices &= adj[u.bit_length()-1] & todo
        while order:
            u,c = order.pop()
            if size+c < rank:
                return
            avail ^= u
            visit(avail & ~adj[u.bit_length()-1], size+1)
    visit((1<<n)-1, 0)
    assert count>0
    print(n, sum(x.bit_count() for x in adj)//2, rank, count)
    return count


def graphs():
    data = (p/'84-rows/kolodyazhny52.g6').read_bytes().strip()
    assert data[0]==115 and len(data)==222 and all(63<=i<127 for i in data)
    pairs = list((i,j) for j in range(52) for i in range(j))
    a = graph(52, (ij for k,ij in enumerate(pairs) if (data[1+k//6]-63)>>(5-k%6)&1))
    b = graph(52, ((i,j) for i,row in enumerate(literal('85-critical/order52.py','UPPER')) for j in row))
    assert a==b and sum(x.bit_count() for x in a)==566
    print('order edges alpha maxima')
    audit(layers(11,[1,3],[1,4],[0,5]),6)
    audit(literal('93-twostep/check.py','masks'),7)
    audit(circ(35,[8,12,14,17]),8)
    audit(circ(45,[1,3,5,12,19]),10)
    assert audit(a,11)==11303
    audit(layers(29,[4,6,7,9],[4,6,13,14],[0,2,3,5]),12)
    audit(circ(63,[1,3,9,15,20,22]),13)


def bounds():
    jtab = [[0],[4,4],[13,10,10],[26,20,18,16],[46,36,31,27,26]]
    deficits = [14,7,3,0]
    for r,slope,want in zip(range(9,13),(35,35,27,35),(25,38,49,62)):
        vals = [max(8+2*(1+2*r-h)*h +4*jtab[r-h][b]+h*(4*b+(p>=9)+(p>=12))
                    for b in range(r-h+1) for p in range(h,r-b+1))
                for h in range(8,r+1)]
        assert all(y+slope*i<=vals[0] for i,y in enumerate(vals))
        # Search all projected order, support and even excess values.
        ub = max(n for n in range(19,vals[0]//8+1) for q in range(19,n+1)
                 for e in range(16,(r-8)*q+1,2) if 8*n*q+slope*e<=vals[0]*q
                 and (q>27 or 2*q<3*e))
        assert ub==want
        print('rank',r,'rows',vals,'order <=',ub)
    assert [r+3+d for r,d in enumerate(deficits,9)]==[26,20,17,15]
    def g(w):
        value = min(r*w+d for r,d in enumerate(deficits,9))
        assert value == 12*w-sum(max(0,w-i) for i in [3,4,7])
        return value
    for k in (2,4,8,16):
        cost = k+k//2+sum(g(i.bit_count()) for i in range(k))+(k>=5)
        print('pieces',k,'contacts >=',cost)
        assert cost=={2:15,4:54,8:157,16:408}[k]
    for C,gains in [(12,[4,8,13,18,25]),(13,[4,8,13,18,23,30]),(14,[4,8,13,18,23,29,35])]:
        last = next(i for i,v in enumerate(gains,1) if v>=5*i)
        lim = max(8*i-1-gains[i-1] for i in range(1,last))
        print('cap',C,'prefix',last,'T4 <=',lim)
        assert lim=={12:13,13:16,14:18}[C]
    # The five extension points with centres 0 and 3, common neighbour 4.
    pentagon = circ(5,[1])
    assert not pentagon[0]>>3&1 and pentagon[0]&pentagon[3]==16
    assert all(any(pentagon[i]>>j&1 for i,j in combinations(triple,2))
               for triple in combinations(range(5),3))
    print('five extensions at slack two checked')


def audit_four():
    # Reuse the first program's shape generator. Reconstruct all labellings
    # and certificates here without quotienting by any top symmetry.
    import runpy
    from collections import Counter
    ns = runpy.run_path(str(p/'91-redirect/four.py'))
    tally = Counter()
    tops = set(range(4))
    tags = [set(x) for n in [2,3] for x in combinations(range(4),n)]
    def minimal(sets):
        return all(a - set().union(*(sets[:i]+sets[i+1:])) for i,a in enumerate(sets))
    total = residual = 0
    for h,needs in ns['shapes'](tally):
        rows = [{i for i,s in enumerate(h) if r in s} for r in range(7)]
        opts = [[a for a in tags if len(a)>=len(s) and
                 all(len(a)+len(rows[r])<=5 for r in s)] for s in h]
        def assignments(rem, chosen):
            if not rem:
                yield chosen
                return
            i = min(rem, key=lambda j:len(opts[j]))
            for a in opts[i]:
                d = dict(chosen)
                d[i] = a
                if any(x in d and y in d and d[x]|d[y]!=tops for x,y in needs):
                    continue
                if all(minimal([d[j] for j in rows[r] if j in d]) for r in h[i]):
                    yield from assignments(rem-{i},d)
        def works(d):
            candidates = [set(x) for k in [2,3] for x in combinations(d,k)
                          if set.intersection(*(d[j] for j in x))
                          and set.union(*(d[j] for j in x)) == tops
                          and minimal([d[j] for j in x])]
            pool = rows+candidates
            missing = [len(tops-set().union(*(d[i] for i in w))) for w in pool]
            for x in candidates:
                for t in set.intersection(*(d[i] for i in x)):
                    tr = {j for j in d if t in d[j]}
                    options = [(w&tr,min(3,len(w&tr)+missing[l]))
                               for l,w in enumerate(pool) if not w&x]
                    if any(not y&z and a+b+2*len(x)<=9
                           for (y,a),(z,b) in combinations(options,2)):
                        return True
            return False
        for d in assignments(set(range(len(h))),{}):
            total += 1
            if works(d):
                continue
            residual += 1
            assert all(len(h[i])==len(d[i]) for i in d)
            def forced(i):
                if len(h[i])!=3 or any(len(rows[r])!=2 for r in h[i]):
                    return False
                omitted = [tops-d[next(iter(rows[r]-{i}))] for r in h[i]]
                return all(len(s)==1 for s in omitted) and len(set.union(*omitted))<3
            assert any(forced(i) for i in d)
    assert (tally['shapes'],total,residual)==(91,226380,96)
    print('four tops, shapes / labellings / forced exchange',tally['shapes'],total,residual)


def supply():
    a=layers(29,[4,6,7,9],[4,6,13,14],[0,2,3,5])
    z=[0,1,2,3,4,5,16,17,18,19,43,44,45,46,53,54,55,56]
    es=[(i,j) for i,j in combinations(z,2) if a[i]>>j&1]
    assert len(es)==6 and len({x for e in es for x in e})==12
    print('exposure at 12',es,'score',len(a)+len(z))
    assert 58+len(z)==62+14
    for r in range(12,90):
        assert 58+4*(r-12)+(r-12)//3>=4*r+10
    # Constants in the two cover arguments after substituting u,v.
    assert 12+9-1>=19 and 9+10==19 and 12+9>=21 and 9+10+2*3>=21
    print('cut 15, protected / unrestricted',19,21)


def density():
    # Ordinary lower bounds and prepared lower bounds of 86. All
    # arithmetic uses achievable orders, never putative exact values.
    lo = [0,2,5,8,13,17,22,27,35,39,45,52,58,63]+[0]*51
    prep = [0]*65
    for i in range(4,65):
        prep[i] = lo[i-1]+4
        for a in range(1,i//2+1):
            b = i-a
            if b>=3:
                prep[i] = max(prep[i],lo[a]+lo[b]+a+1)
            if prep[a] and prep[b]:
                prep[i] = max(prep[i],prep[a]+prep[b]+a+2)
        lo[i] = max(lo[i],prep[i],lo[i-3]+13 if i>=6 else 0)
    print('Ramsey floors up to 64',*lo)
    for b,cut,cap,bound in [(4,7,14,18),(5,16,32,47),(6,64,126,189)]:
        gain = lambda i: lo[i]+min(i,cap-i)+1
        assert gain(cut)>=(b+1)*cut
        assert max((b+4)*i-gain(i)-1 for i in range(1,cut))==bound
        print('threshold',b,'cap >=',cap,'prefix',cut,'bound',bound)


def host_test():
    # All K4-free remainders on five labels. For each intrinsically
    # safe P test full group rows after deleting exactly the shared points.
    from collections import Counter
    from functools import cache
    def bits(x):
        while x:
            u = x & -x
            yield u.bit_length()-1
            x ^= u
    def bare(g):
        return [sum(1<<j for j in bits(row) if not row&g[j]) for row in g]
    def mark_count(g):
        return sum((a^b).bit_count() for a,b in zip(g,bare(g)))//2
    def safe(g,b,s):
        return all(not s&b[i] and all(not s&g[i]&g[j] for j in bits(s&g[i]))
                   for i in bits(s))
    def forbidden(g):
        return any(all(g[i]>>j&1 for i,j in combinations(q,2))
                   for q in combinations(range(len(g)),4))
    def sites(h,t):
        w = 2 if h==1 else 4 if t<=4 else 3
        edges = [(0,1)]
        def u(i,j):
            return w+(h+1)*i+j
        if h==2 and w==4:
            edges.append((2,3))
            def z(i,j):
                return u(i,1+(j%2))
            for i in range(t):
                edges.append((i,u(i,0)))
                for j in range(4):
                    if i//2!=j//2:
                        edges.extend([(i^1,z(i,j)),(j,z(i,j))])
            for i,j in combinations(range(t),2):
                if i//2==j//2:
                    edges.append((u(i,0),u(j,0)))
                    edges.extend((u(i,k),u(j,3-k)) for k in [1,2])
                else:
                    edges.extend([(u(i,0),z(j,i^1)),(u(j,0),z(i,j^1)),(z(i,j),z(j,i))])
        else:
            edges.extend((j,u(i,j)) for i in range(t) for j in range(w))
            edges.extend((u(i,k),u(j,(k+1)%w)) for i,j in combinations(range(t),2)
                         for k in range(w))
        a = graph(w+t*(h+1),edges)
        assert a==bare(a)
        rows = [sum(1<<u(i,j) for j in range(h+1)) for i in range(t)]
        @cache
        def alpha(s):
            if not s:
                return 0
            i = next(bits(s))
            r = s^(1<<i)
            return max(alpha(r),1+alpha(r&~a[i]))
        return a,rows,alpha
    counts=Counter()
    pairs=list(combinations(range(5),2))
    for h,t in [(1,t) for t in range(1,6)]+[(2,t) for t in range(3,6)]:
        a,groups,alpha=sites(h,t)
        for mask in range(1024):
            g=graph(5,[pairs[j] for j in bits(mask)])
            if forbidden(g):
                continue
            b=bare(g)
            good={s for s in range(32) if safe(g,b,s)}
            cap=max(s.bit_count() for s in good)
            for P in good:
                if P.bit_count()!=t:
                    continue
                T=[i for i in range(5) if not P>>i&1 and (P&g[i]).bit_count()<=1]
                rows=[sum(1<<i for i,x in enumerate(T) if g[v]>>x&1) for v in bits(P)]
                sigma=sum(any(g[T[i]]>>T[j]&1 for j in bits(row)) for row in rows for i in bits(row))
                offset=len(T)
                out=[sum(1<<j for j in range(offset) if g[x]>>T[j]&1) for x in T]
                out.extend(row<<offset for row in a)
                for u,row in zip(groups,rows):
                    for i in bits(row):
                        out[i]|=u<<offset
                    for y in bits(u):
                        out[y+offset]|=row
                bo=bare(out)
                assert all(y>>offset==z for y,z in zip(bo[offset:],a))
                assert mark_count(out)<=mark_count(g)+h*sigma
                # At most four old vertices. Directly test every pattern
                # with this old part and a single selected site. Two sites
                # on a triangle are already excluded by bare site edges.
                for s in range(1<<offset):
                    if not safe(out,bo,s):
                        continue
                    live=sum(1<<j for j in range(len(a)) if safe(out,bo,s|(1<<(offset+j))))
                    assert s.bit_count()+alpha(live)<=cap+h
                counts[h,t]+=1
                counts['nonempty']+=bool(sigma)
    assert counts['nonempty']>0
    print('full rows on five vertices, h/t counts',*(f'{h}/{t}={counts[h,t]}' for h in [1,2] for t in range(1,6) if counts[h,t]))
    print('positive spoke counts',counts['nonempty'])


if __name__=='__main__':
    graphs()
    bounds()
    supply()
    density()
    host_test()
    audit_four()
