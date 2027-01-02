"""Local checks for simultaneous compulsory-pair witnesses."""
from itertools import product
from shared_relay_loss import edge, forbidden, safe, subsets, induced, install, bare_rank


def check(r, tip=False):
    O = {}
    A, B, Z = [{s+str(i) for i in range(r)} for s in 'abz']
    E = Z | {'x', 'y'}
    for t in E:
        edge(O, 'w', t)
    for a in A:
        edge(O, a, 'y')
        edge(O, a, 'z'+a[1:])
        for b in B:
            if a[1:] != b[1:]:
                edge(O, a, b)
    for b in B:
        edge(O, b, 'x')
        edge(O, b, 'z'+b[1:])
    if tip:
        edge(O, 't', 'a0')
        edge(O, 't', 'b1')
        E.add('t')
    c = len(E)-1
    F = forbidden(O)
    assert [S for S in subsets(O) if len(S) > c and safe(F, S)] == [E]
    exterior = induced(O, {'x', 'y'})
    tops = [S for S in subsets(exterior) if len(S) == c and safe(F, S)]
    I = {'w', 't'} if tip else {'w'}
    assert A | I in tops and B | I in tops
    assert O['x'] & O['y'] == {'w'}
    # Check crossing projections, including a triangle with tip in I.
    choices = [[(a, b) for a in f & A for b in f & B]
               for f in F if f <= A | B | I]
    for edges in product(*choices):
        assert len(edges) == r*(r-1)
        # A cyclic shift gives the required disjoint matching.
        assert all(('a'+str(i), 'b'+str((i+1) % r)) in edges for i in range(r))
    if tip:
        return
    assert len(tops) == r+2
    old = A | B | I
    rows = [S for S in subsets(old) if safe(F, S) and all(T & S for T in tops)]
    assert rows and all(U & V for U in rows for V in rows)
    out = install(exterior, [{'a0','b0','z1','z2'}, {'a1','b1','z0','z3'}])
    edge(out, 'site0', 'site1')
    assert len(out) == len(O) and bare_rank(out) == c


if __name__ == '__main__':
    for width in (4, 5):
        check(width)
        check(width, True)
    print('compulsory witnesses, projected matchings and row resets passed')
