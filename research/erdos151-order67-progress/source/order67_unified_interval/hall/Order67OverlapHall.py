"""Exact regression tests for Order67OverlapHall.md. No solver required."""
from itertools import combinations
from collections import Counter
from math import comb

# Each integer lists higher-index neighbours by bit position.
EXAMPLES = [
    [
        0x101000001ac5b80, 0x4000000102244f98, 0x20100004dba208, 0x802000008132360, 0x4000000101009f540,
        0x4042000008eae00, 0x8400040ba4a00, 0x100000060071e100, 0x220808000052800, 0x210000020200c0800,
        0x8040240663000, 0x8040010800a04000, 0x810420754000, 0x20000020a0408000, 0x10006020000108000,
        0x200004008400b0000, 0x80c1000001400000, 0x10100081002c00000, 0x184084800000, 0x210000308800000,
        0x209090600000, 0x42400006000000000, 0x10024900000000, 0x4880040400000000, 0x7881e0000000,
        0x3818e20000000, 0x1c033240000000, 0xe0065480000000, 0x7000c6900000000, 0xc0e0001000000000,
        0x44022804000000000, 0x1800e010000000000, 0xe1800400000000, 0x8880184000000000, 0x30010480000000000,
        0x11800301000000000, 0x601800000000000, 0x18801108000000000, 0x1004408000000000, 0x20490040000000000,
        0x21e00400000000000, 0x20e00680000000000, 0x19002600000000000, 0x3044000000000000, 0x4040c800000000000,
        0x46040800000000000, 0x4060000000000000, 0x1900000000000000, 0x4600c000000000000, 0x790000000000000,
        0x20280000000000000, 0x21340000000000000, 0x4e040000000000000, 0x10d00000000000000, 0x10000000000000000,
        0x42000000000000000, 0x4e000000000000000, 0x50000000000000000, 0x8000000000000000, 0x42000000000000000,
        0x44000000000000000, 0x30000000000000000, 0x20000000000000000, 0x20000000000000000, 0x0,
        0x0, 0x0,
    ],
    [
        0x2000400140d876, 0x88000002e81498, 0x40000008004785098, 0x2004000008416990, 0x1000000410260c20,
        0x4000021000364340, 0x6040000008b9280, 0x82080843c00, 0x81000c0933200, 0x28420064b000,
        0x4000002404056c000, 0x108008002008b8000, 0x100c40000280000, 0x1200000500744000, 0x20081040000118000,
        0x140010800a20000, 0x2010c01980000, 0x2010402002080000, 0x820100804900000, 0x20001000148400000,
        0x18040000210000000, 0x84020000a0000000, 0x4010003020000000, 0x209120000000, 0x7881e0000000,
        0x3818e20000000, 0x1c033240000000, 0xe0065480000000, 0x7000c6900000000, 0x1e4040000000000,
        0xba02000000000000, 0x35810000000000000, 0x4034020200000000, 0x43200400000000000, 0x60910400000000000,
        0x66008400000000000, 0x50201c00000000000, 0x488c2000000000000, 0x2a002018000000000, 0x10a60020000000000,
        0x15000580000000000, 0x503800000000000, 0x58812000000000000, 0x600b1000000000000, 0x40591800000000000,
        0x7b202000000000000, 0xc4000000000000, 0x2d020000000000000, 0xb008000000000000, 0x4020000000000000,
        0x69800000000000000, 0x10b60000000000000, 0x240000000000000, 0x2000000000000000, 0x1400000000000000,
        0x14200000000000000, 0xe000000000000000, 0x0, 0x36800000000000000, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0,
    ],
]

def graph(data):
    G = [set() for _ in data]
    for i, mask in enumerate(data):
        assert 0 <= mask < 1 << len(G) and mask % (1 << (i+1)) == 0
        for j in range(i+1, len(G)):
            if mask >> j & 1:
                G[i].add(j)
                G[j].add(i)
    return G


def safe(G, Y):
    return all(not (G[v] & G[w] & Y) and G[v] & G[w]
               for v in Y for w in G[v] & Y)


def overlap(G, A):
    """Compute local demand and three bounds, with ambient labels."""
    B = set(range(len(G))) - A
    q = {y: len(G[y] & A) for y in B}
    mixed = {y for y in B if any(G[y] & G[v] for v in G[y])}
    demand = {}
    for v in sorted(A):
        if len(G[v]) != 13:
            continue
        L = G[v] & A
        j = sum(safe(G, L | {x}) for x in A-L-{v})
        demand[v] = 2*max(0, j-len(G[v] & B))
    credit = {y: max(0, q[y]-2+(y in mixed)) for y in B}
    shared = sum(len(G[y] & demand.keys()) * credit[y] for y in B)
    local = {v: sum(credit[y] for y in G[v] & B) for v in demand}
    return demand, shared, local


def independent_fives(G, H, A):
    # The bit mask for x contains its closed neighbourhood.
    closed = [sum(1 << w for w in G[v] | {v}) for v in range(len(G))]
    N = [closed[v] ^ (1 << v) for v in range(len(G))]
    badpair = {x: 0 for x in H}
    for x, y in combinations(sorted(H), 2):
        if y not in G[x] and any(((closed[x] | closed[y]) & N[v]).bit_count() < 2
                                for v in A):
            badpair[x] |= 1 << y
    count = [0]*3

    def rec(candidates, roots, fail):
        if len(roots) == 5:
            count[0] += 1
            if fail:
                return
            count[1] += 1
            unions = [(0,0)]
            for x in roots:
                unions += [(m | closed[x], t+1) for m,t in unions]
            if all((m & N[v]).bit_count() >= t for m,t in unions for v in A):
                count[2] += 1
            return
        while candidates.bit_count() >= 5-len(roots):
            bit = candidates & -candidates
            candidates ^= bit
            x = bit.bit_length()-1
            rec(candidates & ~closed[x], roots+[x],
                fail or any(badpair[y] & bit for y in roots))
    rec(sum(1 << v for v in H), [], False)
    return count


def no_internal_fourteen(G, A):
    # Here every internal edge is marked. Avoid closing triangles.
    def exists(chosen, remaining):
        if len(chosen) == 14:
            return True
        while len(remaining)+len(chosen) >= 14:
            x = remaining.pop()
            if exists(chosen | {x}, {y for y in remaining
                       if y not in G[x] or not (G[x] & G[y] & chosen)}):
                return True
        return False
    return not exists(set(), set(A))


def verify(data, index):
    G = graph(data)
    A, H, S = set(range(24)), set(range(24,67)), set(range(24,29))
    assert len(G) == 67
    for v in A | H:
        for w in G[v]:
            common = G[v] & G[w]
            assert bool(common) == (v in A and w in A)
            assert not any(G[u] & common for u in common)
    assert all(len(G[v]) == 13 and len(G[v] & A) == 10-v//8 for v in A)
    assert all(len(G[y]) == 11+(y==66) for y in H)
    assert Counter(len(G[y]&A) for y in H) == {2:33, 3:10}
    assert all(G[24+i]&A == {i,16+i} for i in range(5))
    assert all(not (G[y] & S) for y in S)
    target = Counter((frozenset(t),3) for t in combinations(S,2))
    target.update((frozenset([24+i,24+(i+1)%5]),2) for i in range(5))
    target.update((frozenset([x]),2) for x in S for _ in range(3))
    target[frozenset(),2] = 8
    assert Counter((frozenset(G[y]&S),len(G[y]&A)) for y in H-S) == target
    for n in range(1,6):
        for T in combinations(S,n):
            removed = set(T).union(*(G[x] for x in T))
            assert all(len(N-removed) <= 13-n for N in G)
    assert all(G[v] & (G[x] | {x}) for v in A for x in H)
    collisions = []
    for v in sorted(A):
        for x,y in combinations(sorted(H-G[v]),2):
            C = G[v] & (G[x]|G[y])
            if len(C) == 1:
                Y = (G[v]-C)|{x,y}
                assert len(Y) == 14 and safe(G,Y)
                collisions.append((v,x,y,min(C),sorted(Y)))
    demand, supply, local = overlap(G,A)
    assert sum(demand.values()) == [34,36][index] and supply == 30
    assert len(collisions) == [246,221][index]
    assert no_internal_fourteen(G,A) == bool(index)
    print('Example', index+1, 'fixed Hall tests', 31*len(G), 'pair failures', len(collisions))
    print('First (centre, roots, removed position, safe set)',collisions[0])
    print('Demand, supply',sum(demand.values()), supply)
    print('Independent fives / pass pairs / pass all active Hall tests', independent_fives(G,H,A))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for i, data in enumerate(EXAMPLES):
        verify(data, i)
