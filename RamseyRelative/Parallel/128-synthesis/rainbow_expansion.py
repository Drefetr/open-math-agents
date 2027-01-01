"""Finite checks for RainbowExpansion. No Ramsey tables or asymptotic inputs."""
from itertools import combinations
from math import log2
from random import Random

rng = Random(151)


def pairs(S):
    return set(combinations(sorted(S), 2))


def experiment():
    # Generate a K4-free host, using the last vertices as comparison tips.
    n = 19
    users = set(range(n))
    tips = set(range(n, n+4))
    E = set()
    adj = {x: set() for x in users | tips}
    order = sorted(pairs(users | tips))
    rng.shuffle(order)
    for x,y in order:
        if rng.random() < .79 and not (pairs(adj[x] & adj[y]) & E):
            E.add((x,y))
            adj[x].add(y)
            adj[y].add(x)
    edges = E & pairs(users)
    heavy = {e for e in sorted(edges) if rng.random() < .88}
    triangles = {s for s in combinations(sorted(users), 3) if pairs(s) <= heavy}
    parts = {x:rng.randrange(4) for x in users}
    cross = {e for e in heavy if parts[e[0]] != parts[e[1]]}
    rainbow = {s for s in triangles if pairs(s) <= cross}
    original = {z:adj[z] & users for z in tips}
    withdrawn = {z:{x for x in sorted(original[z]) if rng.random()<.2} for z in tips}
    active = {z:original[z]-withdrawn[z] for z in tips}
    threshold = rng.randint(1, 3)
    sparse = set()
    projection = set()
    for z,L in active.items():
        current = L.copy()
        while True:
            H = cross & pairs(current)
            drops = [x for x in current if sum(x in e for e in H)<threshold]
            if not drops:
                projection.update(H)
                break
            x = rng.choice(drops)
            current.remove(x)
            sparse.update(e for e in H if x in e)
    assert len(sparse) <= threshold*sum(map(len,active.values()))
    left = rainbow.copy()
    while left:
        links = {}
        for s in sorted(left):
            for e in sorted(pairs(s)):
                links.setdefault(e,set()).add(s)
        drops = [e for e,T in links.items() if len(T)<threshold]
        if not drops:
            break
        left -= links[rng.choice(drops)]
    for s in sorted(left):
        projection.add(rng.choice(sorted(pairs(s))))
    assert len(rainbow-left)<=threshold*len(edges)
    assert projection <= cross

    h = rng.randint(2, 4)
    classes = []
    rem = users.copy()
    for j in range(4):
        while True:
            S = sorted(x for x in rem if parts[x]==j)
            group = next((s for s in combinations(S,h) if not pairs(s)&E),None)
            if group is None:
                break
            classes.append(group)
            rem -= set(group)
    for x,y in E:
        for j in range(4):
            assert sum(parts[v]==j for v in rem & adj[x] & adj[y])<h
    internal_triples = {s for s in triangles-rainbow if set(s)<=rem}
    assert len(internal_triples)<=2*(h-1)*len(edges)
    for z,L in original.items():
        internal = (pairs(L & rem) & heavy)-cross
        assert 2*len(internal) <= (h-1)*len(L & rem)
    # Test both pools. An adversarial assignment still stays inside a
    # restricted triangle. Filtering at the end may lose its multiplicity.
    for pool in [rem,users-rem]:
        for s in triangles:
            if set(s)<=pool and s in rainbow and s not in rainbow-left:
                assert pairs(s)&projection
        for z,L in original.items():
            for e in pairs(L & pool) & cross:
                assert e in projection | sparse or set(e)&withdrawn[z]
    # Arbitrary recursive splitting. Check smaller-side accounting.
    stack = [users]
    small = []
    charges = 0
    separated = set()
    while stack:
        S = stack.pop()
        if len(S)<4:
            small.append(S)
            continue
        A = set(rng.sample(sorted(S),rng.randrange(1,len(S))))
        B = S-A
        charges += min(len(A),len(B))
        cut = (pairs(S)-pairs(A)-pairs(B)) & edges
        assert not cut & separated
        separated |= cut
        stack.extend([A,B])
    assert charges<=n*log2(n)
    assert separated == edges-set.union(*(pairs(S) for S in small))
    return len(rainbow), len(left), len(classes), len(rem)


if __name__ == "__main__":
    results = [experiment() for _ in range(120)]
    counts = tuple(map(sum,zip(*results)))
    assert min(counts)>0
    print("PASS: 120 trials. Rainbow, surviving, classes, remainder:", counts)
