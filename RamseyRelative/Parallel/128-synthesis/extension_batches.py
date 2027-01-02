"""Check original conditional deficits and intrinsic terminal installations."""
from itertools import combinations, product
from random import Random

from repeated_opening import links, safe
from tip_schedules import graph, subsets
from shared_tip_deletion import control


def trial(rng):
    V = set(range(8))
    E = [e for e in combinations(V, 2) if rng.random() < .44]
    G = links(E, V)
    if any(e <= tips for tips in G.values() for e in G):
        return None
    original = [S for S in subsets(V) if safe(S, G)]
    C = max(map(len, original))
    def delta(X):
        return C-max(len(S) for S in original if X <= S)

    Y = set()
    used = 0
    total = 0
    while True:
        K = set()
        for e, tips in G.items():
            for F in ([e | {z} for z in tips] if tips else [e]):
                if F & Y and not F & K:
                    K.add(rng.choice(sorted(F-Y)))
        U = V-Y-K
        R = graph(U, E)
        assert all(safe(Y | T,G) for T in subsets(U) if safe(T,R))
        d = delta(Y)
        assert d == total
        r = C-len(Y)-d
        A = set(rng.sample(sorted(U),min(4,len(U))))
        h = {i:rng.randint(1,2) for i in A}
        Q = []
        if rng.randrange(2):
            for e in R:
                if e <= A:
                    A.remove(min(e))
            h = {i:1 for i in A}
            X = set(rng.sample(sorted(A),len(A)//2))
            slots = set(rng.sample(sorted(U-A),min(2,len(U-A))))
            for x,y in product(X,A-X):
                if all(z in slots or not (frozenset((x,z)) in R and frozenset((y,z)) in R)
                       for z in U-A):
                    Q.append((x,y))
        def weight(B):
            return sum(h[i] for i in B)
        J = [B for B in subsets(A) if all(not {i,j} <= B for i,j in Q)]
        good = [B for B in J if B and safe(Y | B,G) and delta(Y | B)-d < weight(B)]
        if not good:
            for T in subsets(U):
                if safe(T,R):
                    assert len(T)+max(weight(B) for B in J if B <= T) <= r
            if Q:
                pair = sorted(slots)
                copies = {8+i:i for i in A}
                added = [(8+x,8+y) for x,y in Q]
                for z,i in copies.items():
                    drop = pair[:1] if i in X else pair[-1:]
                    added.extend((z,w) for w in U if w not in drop and
                                 frozenset((i,w)) in R)
            else:
                copies = dict(enumerate([i for i in A for _ in range(h[i])],8))
                added = [(z,w) for z in copies for w in U | copies.keys()
                         if w<z and frozenset((copies[z],copies.get(w,w))) in R]
            out = U | copies.keys()
            F = graph(out,E+added)
            assert max(len(T) for T in subsets(out) if safe(T,F)) <= r
            return used, len(A), len(Q)
        B = rng.choice([B for B in good if not any(P < B for P in good)])
        shift = delta(Y | B)-d
        assert weight(B)-min(h[i] for i in B) <= shift < weight(B)
        total += shift
        Y |= B
        used += 1
        assert len(Y)+total <= C


def family(h):
    # One block, with the hub and its leaf. Distinct blocks are independent
    # conditional on which of the last two vertices is present.
    Z = set(range(2,h+3))
    leaf = h+3
    bank = set(range(h+4,2*h+4))
    v,u = 2*h+4,2*h+5
    V = set(range(u+1))
    E = list(product([0,1],Z))+[(0,leaf),(u,v)]
    E += list(product(bank,Z | {leaf,v}))
    G = graph(V,E)
    assert not any(G.values())
    S = [T for T in subsets(V) if safe(T,G)]
    C = max(map(len,S))
    assert C == h+3 and set.union(*(T for T in S if len(T)==C)) == V
    for B in [{0},{1},{0,1}]:
        assert max(len(T) for T in S if B | {v} <= T) == C-h
    control(h)


if __name__ == "__main__":
    rng = Random(151)
    rows = [r for _ in range(300) if (r := trial(rng)) is not None]
    print("hosts, batches, terminal labels and edges:",len(rows),*map(sum,zip(*rows)))
    for h in [2,3,4]:
        family(h)
    print("original maxima and rebuilt ranks OK")
