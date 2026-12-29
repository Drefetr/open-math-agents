"""Finite controls for the proofs in README.md. No solver or network access."""
import json
from pathlib import Path


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask -= x


def edge(g, x, y):
    assert x != y
    g[x] |= y
    g[y] |= x


def neighbours(g, mask):
    ans = 0
    for x in bits(mask):
        ans |= g[x]
    return ans


def indep(g, mask):
    return not (mask & neighbours(g, mask))


def sets(g, domain):
    family = [0]
    for x in bits(domain):
        family.extend([s | x for s in family if not s & g[x]])
    return family


def rank(family, k, omit=0):
    return [s for s in family if s.bit_count() == k and not s & omit]


def hits(x, family):
    return all(x & s for s in family)


def alpha(family):
    return max(map(int.bit_count, family))


def check_graph(g, n, cap):
    assert len(g) == n
    assert all(indep(g, row) for row in g.values())
    assert alpha(sets(g, sum(g))) <= cap


# The matching is crossed. Exterior indices start at zero with q.
r, p, a, aa, c, cc = (1 << i for i in range(6))
a = [a, aa]
c = [c, cc]
links = sum(a + c)
q = 64


def read(case):
    n, b = case["n"], case["b"]
    P = ((1 << n) - 1) << 6
    g = {x: 0 for x in bits(P | 63)}
    for x, y in case["edges"]:
        edge(g, q << x, q << y)
    edge(g, r, p)
    edge(g, p, q)
    for i in range(2):
        edge(g, r, a[i])
        edge(g, a[i], c[1-i])
    for v, row in zip(a+c, case["rows"], strict=True):
        for j in row:
            edge(g, v, q << j)
    return g, P, b


def audit(name, case):
    g, P, b = read(case)
    C = b + 1
    A, D = [[g[x] & P for x in sh] for sh in (a,c)]
    E = q
    F = P | 63
    J = sets(g, P)
    top, near = rank(J,b), rank(J,b-1)
    assert b >= 3 and alpha(J) <= b
    assert all(hits(x, top) for x in A+D)
    assert hits(A[0]|A[1], near) and hits(D[0]|D[1], near)
    assert all(indep(g, row) for row in g.values())
    all_sets = sets(g, F)
    assert alpha(all_sets) <= C
    maxima = rank(all_sets, C)
    lines = set()
    mixed = []
    def line(part, avoid):
        lines.update(part | s for s in rank(J, C-part.bit_count(), avoid))
    line(r,0)
    line(p,E)
    for i in range(2):
        line(r|c[i], D[i])
        line(p|a[i], E|A[i])
        line(p|c[i], E|D[i])
        line(a[i]|c[i], A[i]|D[i])
        line(p|a[i]|c[i], E|A[i]|D[i])
        mixed.extend(c[i]|s for s in near if not s & (A[i]|D[i]))
    line(r|sum(c), D[0]|D[1])
    line(p|sum(a), E|A[0]|A[1])
    line(p|sum(c), E|D[0]|D[1])
    assert lines == set(maxima) and all(t & q for t in mixed)
    T = P | sum(c)
    K = (P ^ q) | links
    R = T ^ q
    tsets, ksets = sets(g,T), sets(g,K)
    assert max(alpha(tsets), alpha(ksets)) <= b
    Bt, Bk = rank(tsets,b), rank(ksets,b)
    direct = [s for s in all_sets if hits(s,maxima)]
    # Test 07. Keep every input before adjoining compatible a's.
    tests = [[],[]]
    nonmax = []
    for x in tsets:
        maximal = not (T & ~(x | neighbours(g,x)))
        if maximal and hits(x,Bk) and hits(x,mixed):
            tests[0].append(x|r)
        if not hits(x,Bt):
            continue
        plus = x | sum(w for w in a if not g[w]&x)
        if not x & q or hits(plus, Bk):
            tests[1].append(x|p if not x&q else plus)
            if not maximal:
                nonmax.append(x)
    # Three cases over R, with both a's allowed without saturation.
    reduced = [[],[],[]]
    for x in sets(g,R):
        if hits(x,Bk):
            reduced[0].append(x|r)
        if hits(x,Bt):
            reduced[1].append(x|p)
        for B in (a[0],a[1],sum(a)):
            s = x|q|B
            if indep(g,s) and hits(x|B,Bk):
                reduced[2].append(s)
    assert all(s in direct for s in sum(tests+reduced,[]))
    assert bool(direct) == any(tests) == any(reduced)
    assert bool(tests[0]) == bool(reduced[0])
    assert bool(tests[1]) == any(not s & r for s in direct)
    triples = rank(sets(g,63),3)
    three = [s for s in direct if hits(s,triples)]
    four = [s for s in direct if not hits(s,triples)]
    # The exact 06 criterion whenever there is no independent outside hit.
    outside = []
    for sh in (A,D):
        W = sets(g,P & ~(sh[0]|sh[1]))
        one = any(hits(s,top) for s in W)
        tau = min(((x|y).bit_count() for x in W for y in W if hits(x|y,top)),
                  default="inf")
        outside.append((tau,one))
    if not outside[1][1]:
        assert bool(three) == any(
            hits(s,top) and hits(s|D[i],near)
            for i in range(2) for s in sets(g,P & ~(D[1-i]|q)))

    # Matched rows, including the forced 5-cycle at each exclusive q contact.
    Q = g[q] & P
    cycles = []
    for i in range(2):
        j = 1-i
        base = p | c[j] | (A[i] & ~q)
        assert indep(g,base)
        misses = [s for s in maxima if not s & base]
        assert all(q & s for s in misses)
        if not q & A[i]:
            assert set(misses) == {w|s for s in mixed if s & c[i] for w in (r,a[i])}
            for y in bits(Q & D[j] & ~D[i]):
                aug = g[y] & (P ^ q)
                assert hits(aug,misses)
                if not neighbours(g,aug)&A[i]:
                    assert base|aug in direct
        cycles.append([(x,z,y) for x in bits(A[i]) for z in bits(g[x]&P)
                       for y in bits(D[j]&g[z]) if y != x])
    if not g[q]&links and all(Q & (sh[0]|sh[1]) for sh in (A,D)):
        assert direct or any(cycles)

    # Build the comparison itself. The C4 case deletes q, the path keeps it.
    A2 = A[0] & A[1] & ~q
    D2 = D[0] & D[1] & ~q
    if not A2 or not D2:
        u,v = a if not A2 else c
        domain = K
        rows = [u, v, g[u]&K, g[v]&K]
        extra_edges = [(0,1),(1,2),(2,3),(3,0)]
        kind = "cycle"
    else:
        domain = F & ~(p|r)
        x,y = min(bits(A2)), min(bits(D2))
        Nx,Ny = g[x]&P, g[y]&P
        if not Nx&q:
            L,U,kind = Nx,x,"one-A"
        elif not Ny&q:
            L,U,kind = y,Ny,"one-D"
        else:
            L,U,kind = y|(Nx & ~(Ny|q)), Ny & ~q, "two"
        assert hits(L|U,top)
        rows = [sum(a)|L,q,sum(c)|U]
        extra_edges = [(0,1),(1,2)]
    h = {x: g[x]&domain for x in bits(domain)}
    new = [(F+1)<<i for i in range(len(rows))]
    for x,row in zip(new,rows,strict=True):
        h[x] = 0
        for y in bits(row):
            edge(h,x,y)
    for i,j in extra_edges:
        edge(h,new[i],new[j])
    check_graph(h,len(g)+1,C)
    if domain&P == P:
        assert all(h[x]&P == g[x]&P for x in bits(P))

    # Check the distinguishing features used in the text.
    if name == "off-blocked":
        assert len(all_sets) == 366 and not direct and not g[q]&links
        assert outside == [(2,False), (2,False)] and kind == "two"
        assert Nx & Ny & (q << 2)
    if name == "nonmax-q-a":
        assert direct == four == [a[0] | q | (q << 3) | (q << 8)]
        assert len(nonmax) == len(tests[1]) == 1
    if name == "pentagon-cut":
        assert all(any(s & v for s in mixed) for v in c)
        assert all(Q & (sh[0]|sh[1]) for sh in (A,D)) and not any(cycles)
        assert (len(three),len(four)) == (14,80)

    def show(s):
        labels = ["r","p","a","a'","d","d'"] + list(map(str,range(case["n"])))
        return "{" + ",".join(labels[x.bit_length()-1] for x in bits(s)) + "}"

    print("  tops",len(top),"mixed",len(mixed),"C-sets",len(maxima),
          "independent neighbourhoods tested",len(all_sets))
    print("  outside (tau, independent hit)",outside)
    print("  07 inputs passing (r,no r)",list(map(len,tests)),
          "nonmaximal passing without r",len(nonmax))
    print("  reduced (r,p,qa)",list(map(len,reduced)),
          "all extensions by site alpha (3,4)",[len(three),len(four)])
    if direct:
        print("  first per reduced case",*(show(v[0]) if v else "-" for v in reduced))
    print("  matched pentagons",list(map(len,cycles)),
          "comparison",kind,"rows",*(show(s) for s in rows))
    return bool(direct), kind


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())
    checked = {}
    for name, data in cases.items():
        print(name)
        checked[name] = audit(name, data)
    assert {n for n,(ok,_) in checked.items() if not ok} == {"on-blocked","off-blocked"}
    assert {kind for _,kind in checked.values()} == {"cycle","two","one-A","one-D"}
    print("All direct and reduced existence tests agree. All comparisons checked.")
