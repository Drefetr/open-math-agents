"""Independent replay of the ten-position classification.

Read the checked Lean data directly. Python 3.10+, no dependencies.
This verifier uses individual pairs and triples, independent of Lean's
packed row and column permutation test. It needs no graph catalogue.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[2] / "Prescription"
V = range(10)
PAIRS = tuple(combinations(V, 2))
TRIPLES = tuple(combinations(V, 3))
MASK = (1 << 100) - 1
ARROW = (1 << 96) - 1


def edge(i, j):
    return (1 << (10*i+j)) | (1 << (10*j+i))


def has(m, i, j):
    return bool((m >> (10*i+j)) & 1)


def digit(w, i):
    d = (w >> (4*i)) & 15
    assert d < 10
    return d


def parse():
    t = (ROOT / "Tables.lean").read_text(encoding="utf-8")
    pages = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", t)]
    matrices = [(v >> (100*i)) & MASK for v in pages for i in range(32)]
    last = int(re.search(r"last_matrix : bank (\d+)", t).group(1))
    cert = []
    for block in sorted(ROOT.glob("Block*.lean")):
        text = block.read_text(encoding="utf-8")
        for ix, rows in re.findall(r"rows(\d+) : List Nat := \[([^\]]+)\]", text):
            assert int(ix) == len(cert)
            cert.extend(int(x, 16) for x in rows.split(","))
    assert len(cert) == last + 1
    assert not any(matrices[len(cert):])
    return matrices[:len(cert)], cert


def arrow(i, upper, d, a, matrices):
    j = a >> 80
    assert d and (upper & d) == d and j < i
    p = [digit(a >> 40, x) for x in V]
    q = [digit(a, x) for x in V]
    assert sorted(p) == list(V) and all(q[p[x]] == x for x in V)
    left = upper ^ d
    assert all(not has(left, x, y) or has(matrices[j], p[x], p[y]) for x, y in PAIRS)
    return j


def replay():
    matrices, cert = parse()
    levels = []
    rows = Counter()
    links = Counter()
    reached = set()
    for i, (m, w) in enumerate(zip(matrices, cert)):
        assert not any(has(m, x, x) for x in V)
        assert all(has(m, x, y) == has(m, y, x) for x, y in PAIRS)
        tag, a = w & 3, w >> 2
        label = ["four", "head", "triple", "subdivision"][tag]
        rows[label] += 1
        if tag == 0:
            clique = [digit(a, x) for x in range(4)]
            assert len(set(clique)) == 4
            a >>= 16
            arcs = []
            for x, y in combinations(clique, 2):
                arcs.append((edge(x, y), a & ARROW))
                a >>= 96
        else:
            if tag == 1:
                p = [digit(a, x) for x in V]
                a >>= 40
            count, a = a & 31, a >> 5
            arcs = []
            for _ in range(count):
                arcs.append((a & MASK, (a >> 100) & ARROW))
                a >>= 196
            if tag == 1:
                def red(x, y):
                    return p[x] == y or p[y] == x

                assert all(p[x] == x or has(m, x, p[x]) for x in V)
                for x, y, z in TRIPLES:
                    if has(m, x, y) and has(m, y, z) and has(m, z, x):
                        assert not (red(x, y) == red(y, z) == red(z, x))
                for x, y in PAIRS:
                    if not has(m, x, y) or red(x, y) or p[x] == x or p[y] == y:
                        continue
                    if p[x] == p[y]:
                        continue
                    cross = edge(x, p[y]) | edge(y, p[x])
                    assert any((d & cross) == d for d, _ in arcs)
            else:
                required = sum(edge(x, y) for x, y in PAIRS if y < 9 and x//3 != y//3)
                if tag == 3:
                    required ^= edge(3, 6)
                    required |= sum(edge(x, 9) for x in (0, 1, 2, 3, 6))
                    assert required == m
                assert {d for d, _ in arcs} == {
                    edge(x, y) for x, y in PAIRS if has(required, x, y)}
        assert a == 0
        previous = [arrow(i, m, d, r, matrices) for d, r in arcs]
        reached.update(previous)
        links[label] += len(arcs)
        levels.append(1 + max((levels[j] for j in previous), default=0))
    assert matrices[-1] == sum(edge(i, j) for i, j in PAIRS)
    assert reached == set(range(len(cert)-1))
    for label in sorted(rows):
        print(f"{label:12s} {rows[label]:5d} rows, {links[label]:5d} references")
    print(len(cert), "rows,", sum(links.values()), "references, depth", levels[-1])
    print("Every K4-free spanning subgraph of the final complete graph is covered.")


if __name__ == "__main__":
    replay()
