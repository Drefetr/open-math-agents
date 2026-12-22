from itertools import permutations, combinations
from pathlib import Path


def links(n):
    for line in Path("../order67_exclude45/links%d.g6" % n).read_text().splitlines():
        bits = "".join(format(ord(c) - 63, "06b") for c in line[1:])
        a = [set() for _ in range(n)]
        for j in range(n):
            for i in range(j):
                if bits[j * (j - 1) // 2 + i] == "1":
                    a[i].add(j)
                    a[j].add(i)
        if min(map(len, a)) < 2:
            continue
        edges = [(i, j) for i in range(n) for j in a[i] if i < j]
        if all(
            sum(((m >> i) ^ (m >> j)) & 1 for i, j in edges) <= len(edges) - 2
            for m in range(1 << (n - 1))
        ):
            yield a


L = list(links(8)) + list(links(9))
assert len(L) == 68
if __name__ == "__main__":
    import sys

    T = bytearray(1 << 21)
    for a in L:
        if len(a) != 9 or max(map(len, a)) > 4:
            continue
        for i in range(9):
            for j in a[i]:
                if j >= i:
                    continue
                for p in permutations(set(range(9)) - {i, j}):
                    T[
                        sum(
                            1 << (k * (k - 1) // 2 + l)
                            for k in range(7)
                            for l in range(k)
                            if p[l] in a[p[k]]
                        )
                    ] = 1
    assert sum(T) == 91395
    Path(sys.argv[1]).write_bytes(T)
