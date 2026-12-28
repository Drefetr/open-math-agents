"""Local exhaustions for Paired.md. The examples need not be live hosts."""
from itertools import combinations, product
from fold import graph, vertices, simple_tf
from joint import subsets
from blocker import independent
from critical import profile, augment


def arrangements(n):
    pairs = list(combinations(range(n),2))
    for labels in product((0,1,2),repeat=len(pairs)):
        link = graph(n, [e for e,c in zip(pairs,labels) if c])
        if simple_tf(link):
            yield link, [graph(n,[e for e,c in zip(pairs,labels) if c==i]) for i in [1,2]]


def links():
    samples=extensions=exchanges=heavy=0
    common = [0,0,0]
    for n in range(6):
        full = (1<<n)-1
        for h,col in arrangements(n):
            rank,sets = profile(h)
            u = 2-n+rank[-1]
            if not 0 <= u <= 2:
                continue
            for S in sets:
                if S.bit_count()!=rank[-1]:
                    continue
                for w in vertices(full^S):
                    samples += 1
                    # Check for either a larger eligible trace, or a
                    # one-vertex exchange changing the retained neighbourhood.
                    same = any(independent(c,S|(1<<w)) for c in col)
                    swap = any(independent(col[1-i], (S^(1<<z))|(1<<w)) and
                               (col[i][w] & (S^(1<<z)))
                               for i in range(2) for z in vertices(S))
                    assert (not same and not swap)==all((row[w]&S).bit_count()>=2 for row in col)
                    if same:
                        extensions+=1
                    elif swap:
                        exchanges+=1
                    else:
                        heavy+=1
            # If old degrees at v are both two, all marked spokes
            # partition into independent sets for their own link colours.
            for red in subsets(full):
                blue = full^red
                bare = 2-red.bit_count()
                if 0<=bare<=2 and blue.bit_count()+bare==2 and independent(col[0],red) and independent(col[1],blue):
                    # Arrangements here already admit the three-vertex
                    # reduction (or a cheaper one). Equality can have
                    # no hard exterior endpoint except when W is empty.
                    assert bare+n-rank[-1]<=2
                    if bare+n-rank[-1]==2:
                        assert (n==0)==(bare==2)
                        if n:
                            assert rank[-1]<4 and n>rank[-1]
                        common[bare]+=1
    assert heavy and extensions and exchanges
    print('Tight link probes, enlargements, exchanges, remaining heavy:', samples,extensions,exchanges,heavy)
    print('Common degree-two signings at equality by bare count:', common)


def collision():
    # Four-cycle link, alternating colours and an independent shore S.
    # The exchange brings a retained old edge into one side. Test the
    # resulting possible one-vertex replacements with arbitrary exterior
    # attachments, subject to the required cap. Check both the shifted
    # cap and the output graph constructed by the rigidity lemma.
    tested = 0
    for m in range(1,5):
        # vertices 0,1 from S, vertex 2 replaces 1 and sees 0
        n = m+3
        optional = [(i,j) for i,j in combinations(range(n),2) if j>=3]
        for mask in range(1<<len(optional)):
            h = graph(n,[(0,2)]+[optional[k] for k in vertices(mask)])
            if not simple_tf(h):
                continue
            T = tuple(h[i] & ~(1<<2) for i in range(n))
            # Delete 2 explicitly and compress labels to the old base.
            ids = [i for i in range(n) if i!=2]
            g = graph(n-1, [(a,b) for a,b in combinations(range(n-1),2)
                            if T[ids[a]]>>ids[b]&1])
            A = sum(1<<i for i,u in enumerate(ids) if h[2]>>u&1)
            rank,_ = profile(g)
            b = rank[-1]
            if rank[((1<<(n-1))-1) & ~(A|2)]>=b:
                continue
            out = augment(g,1,0,A)
            assert simple_tf(out) and len(out)==n+3 and profile(out)[0][-1]<=b+1
            tested+=1
    assert tested
    print('Direct four-cycle outputs from link exchanges:',tested)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    links()
    collision()
