"""Emit a split tree for the full ambient bound to a fresh scratch file."""
import json
import sys
from pathlib import Path


def generate(data):
    n = data["n"]
    graph = [set() for _ in range(n)]
    for u, v in data["edges"]:
        graph[u].add(v)
        graph[v].add(u)
    bad = [0] * n
    links = [[] for _ in range(n)]
    for u in range(n):
        for v in graph[u]:
            joint = graph[u] & graph[v]
            if not joint:
                bad[u] |= 1 << v
            for w in joint:
                if v < w:
                    links[u].append((v, w))
    stream = bytearray()

    def prove(pool, blocked, goal):
        if goal == 0:
            raise ValueError("safe set found")
        bound = pool.bit_count()
        left = pool
        while left and bound >= goal:
            low = left & -left
            left -= low
            hits = left & blocked[low.bit_length() - 1]
            if hits:
                left -= hits & -hits
                bound -= 1
        if bound < goal:
            stream.append(255)
            return
        v = max((i for i in range(n) if pool >> i & 1),
                key=lambda i: ((blocked[i] & pool).bit_count(), len(links[i])))
        stream.append(v)
        rest = pool ^ (1 << v)
        child = blocked.copy()
        for a, b in links[v]:
            child[a] |= 1 << b
            child[b] |= 1 << a
        prove(rest & ~blocked[v], child, goal - 1)
        prove(rest, blocked, goal)

    prove((1 << n) - 1, bad, data["cap"] + 1)
    return stream


if __name__ == "__main__":
    tree = generate(json.loads(Path(sys.argv[1]).read_text()))
    with open(sys.argv[2], "xb") as out:
        out.write(tree)
