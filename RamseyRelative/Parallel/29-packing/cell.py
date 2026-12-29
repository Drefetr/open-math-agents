"""Prescribed cell types, with common boundary and path, no intercell graph."""
from itertools import combinations, product

BARE = -1
LINKS = range(2, 6)
Q = range(6, 66)
SIGNS = range(2)
SHORES = ((2, 3), (4, 5))


class Cell:
    def vertex(self):
        self.g.append({})
        return len(self.g)-1

    def block(self, n):
        start = len(self.g)
        self.g.extend({} for _ in range(n))
        return range(start, start+n)

    def edge(self, x, y, s=BARE):
        assert x != y and y not in self.g[x]
        self.g[x][y] = self.g[y][x] = s

    def core(self, own, opp):
        h = {t: self.vertex() for t in product(SIGNS, SIGNS, range(4))}
        guards, pairs = [], []
        for (s, i, j), z in h.items():
            self.edge(z, own[i], s)
            if j < 2:
                self.edge(z, opp[j], i ^ j)
                if i == 0:
                    self.edge(z, h[s, 1, j], 1-s)
            if s == 0:
                mate = h[1, 1-i, 1-j if j < 2 else j]
                self.edge(z, mate)
                pairs.append((z, mate))
                for k in range(4):
                    if max(j, k) < 2:
                        continue
                    t = self.vertex()
                    guards.append(t)
                    y = h[1, i, k]
                    self.edge(t, own[1-i])
                    self.edge(z, y, 0)
                    self.edge(t, z, 1)
                    self.edge(t, y, 0)
        return pairs, guards

    def attach(self, i, collection, pair):
        start = 6 + 5*(3*(i-2)+collection)
        for bit, z in enumerate(pair):
            self.edge(z, start+bit)
            self.edge(z, start+bit+3)

    def __init__(self, special):
        self.special = special
        self.g = []
        self.block(66)
        self.edge(0, 1)
        for side, shore in enumerate(SHORES):
            for i in shore:
                self.edge(0, i, side)
        for i, j in product(*SHORES):
            self.edge(i, j, 1 ^ (i & 1) ^ (j & 1))
        for t in Q[:-1]:
            self.edge(t, t+1)
        self.F = {i: self.block(54000) for i in LINKS}
        self.S = {i: self.block(13500) for i in LINKS}
        self.D = {(i, s): self.block(54) for i, s in product(LINKS, SIGNS)}
        self.H = {(i, s): self.block(2*40446) for i, s in product(LINKS, SIGNS)}
        self.extra = {(i, s): self.block(22 if special else 0)
                      for i, s in product(LINKS, SIGNS)}
        self.coredata, self.slots, self.W = {}, {}, {}
        if special:
            for own, opp in (SHORES, SHORES[::-1]):
                self.coredata[own] = self.core(own, opp)
                self.slots[own] = []
                for u, v in combinations(Q, 2):
                    if u+1 == v:
                        continue
                    x, y = self.vertex(), self.vertex()
                    self.slots[own].append((x, y))
                    for a, b in [(x, y), (x, u), (y, v), (x, own[0]), (y, own[1])]:
                        self.edge(a, b)
                for i in own:
                    x, y = self.vertex(), self.vertex()
                    self.W[i] = (x, y)
                    self.edge(x, y)
                    self.edge(x, opp[0])
                    self.edge(y, opp[1])
                    self.attach(i, 2, (x, y))

        self.plain = {}
        for i in LINKS:
            old = {s: sorted(z for z, t in self.g[i].items() if z >= 66 and t == s)
                   for s in SIGNS}
            guards = iter(self.S[i])
            if special:
                self.edge(1, next(guards))
                for u in Q:
                    for _ in range(10):
                        self.edge(u, next(guards))
            for z in self.F[i]:
                self.edge(i, z)
            for z in self.S[i]:
                self.edge(i, z)
            for s in SIGNS:
                for z in self.D[i, s]:
                    self.edge(i, z, s)
            for s in SIGNS:
                self.helpers(i, s, old[1-s], guards)

    def pairs(self, i, s):
        for line in (self.H[i, s], self.extra[i, s]):
            for z in line[::2]:
                yield z, z+1

    def helpers(self, i, s, old, guards):
        assign = {}
        dest = self.D[i, s]
        for pos, z in enumerate(self.D[i, 1-s]):
            b, j = divmod(pos, 9)
            assign[z] = [dest[9*b + (j+k) % 9] for k in range(1, 5)]
        for b, z in enumerate(old):
            assign[z] = list(dest[9*b:9*b+4])
        pairs = self.pairs(i, s)
        for z, helpers in assign.items():
            for y in helpers:
                self.edge(z, y, s)
            for left in (0, 2):
                pair = next(pairs)
                self.edge(*pair, s)
                G = next(guards), next(guards)
                for t, y in zip(pair, helpers[left:left+2]):
                    for u in (z, y, *G):
                        self.edge(t, u, 1-s)
        for x, y in combinations(assign, 2):
            if set(assign[x]).isdisjoint(assign[y]):
                continue
            pair = next(pairs)
            self.edge(*pair)
            self.edge(pair[0], x)
            self.edge(pair[1], y)
        self.plain[i, s] = []
        for pair in pairs:
            if len(self.plain[i, s]) < 2:
                self.plain[i, s].append(pair)
            self.edge(*pair)
        for pair in self.pairs(i, s):
            self.attach(i, s, pair)
