"""Finite graph for the two signs. No senders, seeds or score boosters."""
from itertools import product


def build(d, g):
    b = 105*d
    m = 2*b+g
    n = 4*b+2*m
    host = [0]*(n+d)
    marked = {}

    def edge(x, y, sign=None):
        assert x != y and not (host[x] >> y & 1)
        host[x] |= 1 << y
        host[y] |= 1 << x
        if sign is not None:
            marked[min(x, y), max(x, y)] = sign

    for i, j, s in product(range(2), range(d), range(5)):
        offset = b*i + 105*j
        start = offset + 21*s
        for c, x, y in product(range(7), range(3), range(3)):
            edge(start+3*c+x, start+3*((c+1) % 7)+y, i if c == x == y == 0 else None)
        for p in (0, 3):
            edge(start+p, offset+21*((s+1) % 5)+p, 1-i)
            edge(n+j, start+p, 0)  # placeholder on deleted pairs, never signed
        edge(n+j, start+12)

    for s in range(b):
        edge(2*b+2*s, 2*b+2*s+1)
    for t in range(m):
        for p in range(m):
            if t != p:
                edge(4*b+t, 4*b+m+p)
        for i in range(2):
            u = 4*b+i*m+t
            if t < 2*b:
                edge(u, 2*b+t)
            for block in range(5*d):
                c = (t//2 % 21)//3 if t < 2*b and t//2//21 == block else 2
                for shift in (0, 2, 4):
                    for a in range(3):
                        edge(u, (1-i)*b+21*block+3*((c+shift) % 7)+a)
    sides = []
    for i in range(2):
        side = [a & ((1 << n)-1) for a in host[:n]]
        for (u, v), sign in marked.items():
            if v < n and sign != i:
                side[u] &= ~(1 << v)
                side[v] &= ~(1 << u)
        sides.append(side)
    return host, sides, marked
