"""Necessary degree populations for unions of spanning 25-vertex witnesses.

Pass an exhaustive CSV of allowed individual witness populations for all
layers from 108 through the requested ceiling. Missing layers count as empty.
Use --through111 only with an input that also treats 111. See Transfer.md.
"""
import argparse
import csv
import hashlib
import itertools as it
from collections import Counter
from functools import cache
from pathlib import Path

FIELDS = "M E_Q d8 d9 d10 d11 d12".split()
OUT = ("M_R E d8 d9 d10 d11 d12 single only108 only109 only110 "
       "mixed108_109 proper keep").split()

# All simple graphs with 1,2,3 edges, omitting isolates.
SHAPES = {
    1: (((0, 1),),),
    2: (((0, 1), (0, 2)), ((0, 1), (2, 3))),
    3: (((0, 1), (2, 3), (4, 5)), ((0, 1), (0, 2), (3, 4)),
        ((0, 1), (1, 2), (2, 3)), ((0, 1), (0, 2), (0, 3)),
        ((0, 1), (1, 2), (2, 0))),
}


def read(path):
    out = {m: set() for m in range(108, 112)}
    with path.open(newline="", encoding="utf-8-sig") as f:
        reader = csv.DictReader(f)
        assert set(FIELDS) <= set(reader.fieldnames)
        for r in reader:
            m, e, *p = (int(r[k]) for k in FIELDS)
            assert e == 2*m-200 and min(p) >= 0 and sum(p) == 25
            assert sum(i*n for i, n in enumerate(p)) == e
            if m in out:
                out[m].add(tuple(p))
    return out


def populations(m):
    e = 2*m-200
    for c, d, f in it.product(*(range(e//i+1) for i in (2, 3, 4))):
        b = e-2*c-3*d-4*f
        a = 25-b-c-d-f
        if min(a, b) >= 0:
            yield a, b, c, d, f


@cache
def signatures(t):
    """Labels 1..4 are degree excesses in R. Decrement by omitted degree."""
    out = set()
    for edges in SHAPES[t]:
        deg = Counter(v for edge in edges for v in edge)
        for label in it.product(*(range(deg[v], 5) for v in range(len(deg)))):
            need = tuple(label.count(i) for i in range(5))
            change = [-n for n in need]
            for v, a in enumerate(label):
                change[a-deg[v]] += 1
            count = Counter(tuple(sorted((label[v], label[w]))) for v, w in edges)
            out.add((need, tuple(change), tuple(sorted(count.items()))))
    return sorted(out)


def classes(p, t, allowed):
    """Return possible edge classes and classes present in every omission."""
    used, mandatory = set(), None
    for need, delta, count in signatures(t):
        if any(x > n for x, n in zip(need, p)):
            continue
        q = tuple(n+x for n, x in zip(p, delta))
        if q not in allowed:
            continue
        forced = set()
        for (i, j), n in count:
            used.add((i, j))
            size = p[i]*p[j] if i != j else p[i]*(p[i]-1)//2
            assert 1 <= n <= size
            if n == size:
                forced.add((i, j))
        mandatory = forced if mandatory is None else mandatory & forced
    return used, mandatory


def flags(m, p, allowed):
    single = p in allowed[m]
    choice = {s: classes(p, m-s, allowed[s]) for s in range(108, m)}
    # None denotes the absence of any candidate. The empty set denotes
    # a nonempty family having no edge in every member.
    sets = [required for _, required in choice.values() if required is not None]
    proper = bool(sets) and not set.intersection(*sets)
    only = [s in choice and choice[s][1] == set() for s in (108, 109, 110)]
    mixed = ""
    if m == 110:
        singles, _ = choice[109]
        _, pairs = choice[108]
        mixed = int(pairs is not None and bool(singles - pairs))
        assert proper == bool(any(only) or mixed)
    return (int(single), *map(int, only), mixed, int(proper), int(single or proper))


def direct(m, p, allowed):
    """Independent enumeration on labelled vertices through 110 union edges."""
    labels = [i for i in range(1, 5) for _ in range(p[i])]
    edges = tuple(it.combinations(range(len(labels)), 2))
    first, second = set(), None
    for t in range(1, m-107):
        for omitted in it.combinations(edges, t):
            q = list(p)
            for v, d in Counter(x for edge in omitted for x in edge).items():
                if labels[v] < d:
                    break
                q[labels[v]] -= 1
                q[labels[v]-d] += 1
            else:
                if tuple(q) not in allowed[m-t]:
                    continue
                if t == 1:
                    first.update(omitted)
                else:
                    second = set(omitted) if second is None else second.intersection(omitted)
    single = p in allowed[m]
    a = (m == 109 and len(first) >= 2) or (m == 110 and second == set())
    b = m == 110 and len(first) >= 2
    mixed = int(second is not None and bool(first - second)) if m == 110 else ""
    proper = bool(a or b or mixed)
    return int(single), int(a), int(b), 0, mixed, int(proper), int(single or proper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--through111", action="store_true")
    args = parser.parse_args()
    assert args.input.resolve() != args.output.resolve()
    allowed = read(args.input)
    print("Input SHA256", hashlib.sha256(args.input.read_bytes()).hexdigest())
    data = []
    print("M_R arithmetic single only108 only109 only110 mixed108_109 proper keep must_be_single")
    for m in range(108, 112 if args.through111 else 111):
        layer = []
        for p in sorted(populations(m)):
            result = flags(m, p, allowed)
            if m <= 110:
                assert result == direct(m, p, allowed)
            layer.append(result)
            data.append((m, 2*m-200, *p, *result))
        totals = [sum(col) if col[0] != "" else "-" for col in zip(*layer)]
        assert totals[0] == len(allowed[m])
        print(m, len(layer), *totals, totals[-1]-totals[-2])
    with args.output.open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(OUT)
        writer.writerows(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
