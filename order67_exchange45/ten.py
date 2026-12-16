from functools import lru_cache
from pathlib import Path
import os, subprocess, sys
from reduce import graph, rows

if not __debug__:
    raise RuntimeError("assertions required")


def cover(t, forced):
    a = graph(t)
    tri = {(1 << i) | (1 << j) | (1 << k) for i in range(11) for j in a[i] for k in a[i] & a[j]}
    masks = [m for m in range(2048) if 4 <= m.bit_count() <= 7 and all(m & x != x for x in tri)]

    def bound(i):
        needs = [f for f in forced if f >> i & 1]
        options = {
            sum(1 << j for j, f in enumerate(needs) if m & f == f) for m in masks if m >> i & 1
        }

        @lru_cache(None)
        def cost(s):
            if not s:
                return 0
            return 1 + min(cost(s & ~m) for m in options if m & (s & -s))

        return len(a[i]) + cost((1 << len(needs)) - 1)

    return [bound(i) for i in range(11)]


def signature(a, h):
    return tuple(sorted(len(a[i] & h) for i in h))


def main(scan, graph6, output):
    lines = subprocess.run(
        [scan, "11", "force", "50000"],
        input=Path(graph6).read_text(),
        text=True,
        stdout=subprocess.PIPE,
        check=True,
    ).stdout.splitlines()
    bounds = Path("bounds.txt").read_text().splitlines()
    assert len(lines) == len(bounds) == 32
    with open(output, "w") as out:
        for line, old in zip(lines, bounds):
            t, _, *forced = map(int, line.split())
            code, *d = map(int, old.split())
            assert t == code and len(d) == 11
            print(t, *map(max, d, cover(t, forced)), file=out)
    data = list(rows(output))
    assert {t for t, a, w, h, B, s, f, s0 in data if s >= s0} == {8624533838211272}
    sizes = {f for t, a, w, h, B, s, f, s0 in data if s >= s0}
    assert sizes == set(range(6, 12))
    print("All pivot codes", sorted({row[0] for row in data}))
    for f in sorted(sizes):
        allowed = {signature(a, set(h)) for t, a, w, h, B, s, g, s0 in data if g == f}
        degrees = {f - 1 - len(p) for p in allowed}
        assert max(degrees) <= 4
        lines = subprocess.run(
            [
                os.environ.get("GENG", "geng"),
                "-q",
                "-k",
                "-d" + str(min(degrees)),
                "-D" + str(max(degrees)),
                str(f),
            ],
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        ).stdout.splitlines()
        assert lines
        kept = 0
        for line in lines:
            assert ord(line[0]) - 63 == f
            bits = "".join(format(ord(c) - 63, "06b") for c in line[1:])
            a = graph(int(bits[::-1], 2))[:f]
            if all(signature(a, set(range(f)) - a[i] - {i}) in allowed for i in range(f)):
                kept += 1
        print("f, tested, retained", f, len(lines), kept, flush=True)
        assert kept == 0


if __name__ == "__main__":
    main(*sys.argv[1:])
