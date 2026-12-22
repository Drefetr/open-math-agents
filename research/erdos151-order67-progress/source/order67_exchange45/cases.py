"""Final labelled checks for enlargement and regular residuals."""

from link9 import L, combinations
from pathlib import Path
from subprocess import run
import sys

sys.path.insert(0, "../order67_exclude45")
from make_extensions import graph6_from_code

if not __debug__:
    raise RuntimeError("assertions required")


def graph(t, n):
    a = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i):
            if t >> (i * (i - 1) // 2 + j) & 1:
                a[i].add(j)
                a[j].add(i)
    return a


def sig(a, h):
    return tuple(sorted(tuple(sorted(len(a[j] & h) for j in a[i] & h)) for i in h))


def parse(lines, n):
    for l in lines.splitlines():
        t, *parts = l.split(";")
        masks = {}
        for part in parts:
            i, *M = map(int, part.split())
            masks[i] = [{j for j in range(n) if m >> j & 1} for m in M]
        yield int(t), masks


def independent(a, h):
    return all(not a[i] & h for i in h)


def enlarge():
    options = {
        sig(a, set(c)) for a in L for k in range(len(a) + 1) for c in combinations(range(len(a)), k)
    }
    codes = []
    for t in map(int, Path("obj/enlarge2").read_text().splitlines()):
        a = graph(t, 11)
        if all(sig(a, h) in options for h in a):
            codes.append(t)
    print("After link signatures", len(codes), flush=True)
    s = "".join(graph6_from_code(11, t) + "\n" for t in codes)
    out = run(["obj/finish", "special"], input=s, text=True, check=True, capture_output=True).stdout
    Path("obj/special").write_text(out)
    retained = {}
    for t, masks in parse(out, 11):
        a = graph(t, 11)
        forced = {i for i, M in masks.items() if not M}
        if any(len(a[i]) > 6 for i in forced):
            continue
        if len(forced) > 2 or any(j not in a[i] for i, j in combinations(forced, 2)):
            continue
        retained[t] = masks
    print("After the clique test", list(retained))
    assert not retained


def regular():
    # Degree-eight x would have a three-vertex external neighbour set C.
    # For each possible centre of C, constrain its row by the exchange test.
    data = list(parse(Path("obj/five7").read_text(), 12))
    assert len(data) == 9
    for t, masks in data:
        a = graph(t, 12)
        assert all(len(h) == 5 for h in a) and len(masks) == 12
        for x, M in masks.items():
            if not M:
                continue
            # Every allowed row together with v is an induced part of the
            # centre link. Match x by requiring enough total degree there.
            for m in M:
                h = m | {x}
                assert len(h) == 5
                assert len(a[x] & m) == 2
                assert sorted(len(a[j] & h) for j in h) == [1, 1, 2, 2, 2]
                assert all(len(a[j] & h) == 2 for j in a[x] & m)
            # The centre of that P5 has link degree at most three.
            # Thus C cannot be a two-edge path, leaving a single edge.
            for m in M:
                for q in M:
                    if not independent(a, m & q):
                        continue
                    for mask in range(32):
                        r = {j for k, j in enumerate(sorted(a[x])) if mask >> k & 1}
                        b = [s & a[x] for s in a] + [m & a[x], q & a[x], r]
                        b[12].add(13)
                        b[13].add(12)
                        for j in (12, 13, 14):
                            for k in b[j]:
                                b[k].add(j)
                        V = a[x] | {12, 13, 14}
                        if any(not independent(b, b[i]) or len(b[i]) < 2 for i in V):
                            continue
                        assert all(sig(b, V) != sig(c, set(range(8))) for c in L[:7])
    for a in L:
        for v, h in enumerate(a):
            r = set(range(len(a))) - h - {v}
            if sorted(len(a[i] & r) for i in r) != [1, 1, 2, 2, 2]:
                continue
            for i in r:
                if len(a[i] & r) == 2 and all(len(a[j] & r) == 2 for j in a[i] & r):
                    assert len(a[i]) <= 3
    print("Regular residuals excluded")


if __name__ == "__main__":
    regular()
    enlarge()
