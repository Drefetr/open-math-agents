"""Independent controls for 108. Use Python 3.10+ with assertions on."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Enable assertions")

SQUARE = "08 0B 1A 1C 2A 2C 3B 46 48 4A 57 59 5B 69 6C 78 89 8C 9A AB BC"
CYCLE = "03 06 09 0A 14 17 1A 25 28 29 37 38 46 48 49 56 57 5A 79 8A"
PENTAGON = "01 12 23 34 45 56 06 07 78 89 9A 0A 37 57 4A 2A 18 48 69 39"


def edges(s):
    return [tuple(int(x, 16) for x in pair) for pair in s.split()]


def subsets(xs):
    for k in range(len(xs) + 1):
        for sub in combinations(xs, k):
            yield frozenset(sub)


def check_lean(definition, literal):
    src = Path(__file__).with_name("Nine.lean").read_text()
    body = src.split("def " + definition + " ", 1)[1].split(":=", 1)[1].split("\n\n")[0]
    clauses = re.findall(r"\(([a-m]) && (\([a-m |]+\)|[a-m])\)", body)
    assert len(clauses) == body.count("&&")
    found = [(ord(x)-97, ord(y)-97) for x, ys in clauses
             for y in re.findall("[a-m]", ys)]
    assert sorted(found) == sorted(edges(literal))
    assert body.count("||") == len(found)-1


def graph(n, literal):
    g = [set() for _ in range(n)]
    for i, j in edges(literal):
        assert 0 <= i < j < n and j not in g[i]
        g[i].add(j)
        g[j].add(i)
    assert all(not (g[i] & g[j]) for i in range(n) for j in g[i])
    return tuple(map(frozenset, g))


def solver(g):
    @cache
    def alpha(available):
        if not available:
            return 0
        i = max(available, key=lambda v: len(g[v] & available))
        rest = available - {i}
        return max(alpha(rest), 1 + alpha(rest - g[i]))
    return alpha


def audit(name, rows, literal, permitted, payment):
    g = graph(len(rows), literal)
    for i, j in edges(literal):
        if "." not in (rows[i], rows[j]):
            assert frozenset([rows[i], rows[j]]) in permitted
    hist, profile = Counter(), Counter()
    for s in subsets(range(len(rows))):
        if any(g[i] & s for i in s):
            continue
        hist[len(s)] += 1
        labels = frozenset(rows[i] for i in s) - {"."}
        assert len(s) <= 2 + payment(labels), (name, s, labels)
        profile[labels] = max(len(s), profile[labels])
    # Second computation branches on a vertex, comparing all induced profiles.
    alpha = solver(g)
    for allowed in subsets(sorted(set(rows)-{"."})):
        mask = frozenset(i for i, label in enumerate(rows)
                         if label == "." or label in allowed)
        best = alpha(mask)
        assert best == max(a for used, a in profile.items() if used <= allowed)
        assert best <= 2 + payment(allowed), (name, allowed)
    print(name, *(hist[k] for k in range(max(hist)+1)))


def square():
    check_lean("free13", SQUARE)
    # Maximize over real restorations. Only a selection containing both
    # x and y can receive the missed-top bonus.
    for mode in ("far", "one", "both"):
        forbidden = {"cd", "dw", "wz", "zc", "xz"}
        if mode == "both":
            forbidden.add("yz")
        pairs = [frozenset(e) for e in forbidden]
        ind = [s for s in subsets("xycdzw") if not any(e <= s for e in pairs)]
        needs = dict(x="X", y="Y", c="L", d="B", z="LBR", w="LBS")

        def payment(labels):
            usable = {v for v, need in needs.items() if set(need) <= labels}
            return max(len(s) + int(mode != "far" and {"x", "y"} <= s)
                       for s in ind if s <= usable)

        extra = dict(far=" 13", one="", both=" 38")[mode]
        permitted = set(map(frozenset, ["LB", "LR", "LS", "BR", "BS", "RS", "XR"]))
        if mode != "one":
            permitted.add(frozenset("XY" if mode == "far" else "YR"))
        audit(mode, "XXYYLLBBRS...", SQUARE+extra, permitted, payment)


def cycles():
    check_lean("cycleFree", CYCLE)
    check_lean("pentagonFree", PENTAGON)
    audit("three pairings", ".LLBBBRRRSS", CYCLE,
          set(map(frozenset, combinations("LBRS", 2))),
          lambda a: 2 if len(a) >= 3 else int(bool(a & set("LBR"))))
    ok = set(map(frozenset, ("LB", "WU", "UP", "PQ", "QV", "VW")))
    ok.update(frozenset([x, y]) for x in "LB" for y in "WUPQV")

    def pay(a):
        if ("L" in a and ("V" in a or set("WP") <= a) or
                "B" in a and ("U" in a or set("WQ") <= a)):
            return 2
        return int(bool(a & set("LB")))

    audit("endpoint hits", "WLBLBLBUPQV", PENTAGON, ok, pay)


def projection():
    # r,s,u0,v0,u1,v1. Enumerate every retained site pattern.
    g = graph(6, "01 02 05 13 14 23 45")
    rows = "RSLBLB"
    independent = [s for s in subsets(range(6)) if all(not g[i] & s for i in s)]
    assert [s for s in independent if len(s) >= 3] == [{0, 3, 4}, {1, 2, 5}]
    counts, filtered = Counter(), Counter()
    for kept in subsets(range(6)):
        y = len(kept)-2
        if y < 0:
            continue
        counts[y] += 1
        if y == 0:
            keep = any(g[i] & kept for i in kept)
        else:
            duplicate = {2, 4} <= kept or {3, 5} <= kept
            keep = not (y == 1 and duplicate)
            for i, j in combinations(kept, 2):
                if rows[i] != rows[j] and j not in g[i] and not (g[i] & g[j] & kept):
                    keep = False
        filtered[y] += int(keep)
        for met in subsets("LBRS"):
            live = {i for i in kept if rows[i] not in met}
            bound = max(len(s) for s in independent if s <= live)
            conditions = [int(bool(live))]
            if any(j not in g[i] for i, j in combinations(live, 2)):
                conditions.append(2)
            if {0, 3, 4} <= live or {1, 2, 5} <= live:
                conditions.append(3)
            assert max(conditions) == bound
    assert [counts[y] for y in range(5)] == [15, 20, 15, 6, 1]
    assert [filtered[y] for y in range(5)] == [7, 10, 10, 4, 1]
    print("retained patterns", *(counts[y] for y in range(5)))
    print("after site tests", *(filtered[y] for y in range(5)))


def degree_bound(k, previous, integral):
    result = [0]
    for n in range(1, len(previous)+k+2):
        f = {d: n*d - 2*d*d - 2*previous[n-1-d]
             for d in range(max(0, n-len(previous)), min(n-1, k)+1)}
        if integral:
            # DP on individual degrees and exact total degree.
            previous_sums = {0: 0}
            for _ in range(n):
                sums = {}
                for t, val in previous_sums.items():
                    for d, fd in f.items():
                        v = val + fd
                        if t+d not in sums or sums[t+d] < v:
                            sums[t+d] = v
                previous_sums = sums
            choices = [t//2 for t, v in previous_sums.items() if v >= 0 and t % 2 == 0]
        else:
            # Continuous relaxation. Intersect each segment with F = 0.
            avg = [Fraction(d) for d in f if f[d] >= 0]
            avg.extend(u - Fraction(f[u]*(d-u), f[d]-f[u])
                       for u in f for d in f if u < d and f[u] < 0 <= f[d])
            choices = [ceil(n*b/2) for b in avg if 2*ceil(n*b/2) <= n*max(f)]
        if not choices:
            break
        result.append(min(choices))
    return result


def small():
    real, integer = [0], [0]
    for k, bound in enumerate((2, 5, 8, 13, 18, 23, 29, 36, 43, 51), 1):
        real = degree_bound(k, real, False)
        integer = degree_bound(k, integer, True)
        if k == 5:
            # The paper excludes 19 edges at order 14 by the degree-two cycle.
            assert real[14] == integer[14] == 19
            real[14] = integer[14] = 20
        assert len(real)-1 == len(integer)-1 == bound
        assert all(a <= b for a, b in zip(real, integer))
        print("order bound", k, bound, "last edge bounds", *real[-4:])
    for n, steps, cap in [(35, (8, 12, 14, 17), 8), (45, (1, 3, 5, 12, 19), 10)]:
        g = [frozenset((i+s*d) % n for d in steps for s in (-1, 1)) for i in range(n)]
        for i, ns in enumerate(g):
            assert i not in ns and all(i in g[j] and not g[j] & ns for j in ns)
        # Translation sends a chosen point to 0.
        assert 1 + solver(g)(frozenset(range(1, n)) - g[0]) == cap
        # Independently generate every increasing selection through 0,
        # using cyclic differences directly.
        counts = Counter()

        def extend(selected, candidates):
            counts[len(selected)] += 1
            for x in candidates:
                extend(selected + [x], [z for z in candidates if z > x and
                       min(z-x, n-z+x) not in steps])

        extend([0], [i for i in range(1, n) if min(i, n-i) not in steps])
        assert max(counts) == cap
        print(n, "through 0", *(counts[k] for k in range(1, cap+1)))


# Kolodyazhny (84-rows) and Nagda, Raghavan, Thakurta (3-13-60-1).
G52 = 's?AEa_?y???FEI?CY@?F?QIR?_?KGOLO@?B?DE@@@@Ca?`g?_?CCAPADwk_??C_WiO?wtG@@?P?CcICBODKGCo_AQA?KLOBwI_C??aQ?w?AADI?G?GG?B`co??AILAK?CGcg?AK@H?SOWaC???_Q@aQc?E_g@A?mC?`??BQ@OA?_J_EOGO@qG?CKAAOOD?Oxo_?IG_PAI`_G?E@?oAA_II??EB?@yG'
G60 = '{?@KIchdISchChAC_dGCh?Ac?dG?dG?Qe?ChO?dH?ASq?ChQ?ChGOASaO?dGO?Ch?O?QcAO?dG?O?dGH??Qc?Q?Ch?AO?dK?G?ASg?Q?ChG?Q?Chc?H?ASh?AO?dH??Q?ChC_@G?QcG?AO?dG??AO?dGC_@G?Qc?G?Q?Ch?O?A??dG?c?H?AS_@G?Q?Ch{?H?AO?cO?c?H?ASCGH?AO?dKh??A??ChQ?C_@G?QED?????QdHs?H?AO?_GQ?C_@G?Q_C_@G?Q?EgHOAO?c?HQC?H?AO?c?FiSh?AO?c?G'


def witness(data, n, cap, m, remove=()):
    codes = [ord(c)-63 for c in data]
    assert all(0 <= c < 64 for c in codes)
    if n <= 62:
        assert codes[0] == n
        start = 1
    else:
        assert codes[0] == 63 and 4096*codes[1] + 64*codes[2] + codes[3] == n
        start = 4
    bits = ''.join(f"{c:06b}" for c in codes[start:])
    size = n*(n-1)//2
    assert len(bits) >= size and bits[size:] == '0'*(-size % 6)
    g = [set() for _ in range(n)]
    for j in range(n):
        for i in range(j):
            if bits[j*(j-1)//2+i] == '1':
                g[i].add(j)
                g[j].add(i)
    for i, j in remove:
        g[i].remove(j)
        g[j].remove(i)
    assert sum(map(len, g)) == 2*m
    assert all(i not in g[i] and all(i in g[j] and not g[i] & g[j]
                                     for j in g[i]) for i in range(n))
    # Branch on a maximum-degree vertex, testing for cap+1 and cap.
    def reaches(v, target):
        if target == 0:
            return True
        if len(v) < target:
            return False
        i = max(v, key=lambda j: len(v & g[j]))
        w = v-{i}
        return reaches(w-g[i], target-1) or reaches(w, target)

    assert not reaches(set(range(n)), cap+1) and reaches(set(range(n)), cap)

    # Independent decoding in the reverse vertex order. Generate all sets
    # of size >= cap, choosing the next vertex in increasing bit order.
    nz = [0]*n
    code = int.from_bytes(data.encode(), "big")  # ordinary ASCII, six bits per value below
    pos = -size % 6
    for hi in range(n-1, 0, -1):
        for lo in range(hi-1, -1, -1):
            byte = (code >> (8*(pos//6))) & 255
            if (byte-63) >> (pos % 6) & 1:
                nz[hi] |= 1 << lo
                nz[lo] |= 1 << hi
            pos += 1
    for i, j in remove:
        nz[i] ^= 1 << j
        nz[j] ^= 1 << i
    assert nz == [sum(1 << j for j in ns) for ns in g]

    def count(available, need):
        if not need:
            assert not available
            return 1
        total = 0
        while available.bit_count() >= need:
            bit = available & -available
            available ^= bit
            total += count(available & ~nz[bit.bit_length()-1], need-1)
        return total

    tops = count((1 << n)-1, cap)
    assert tops > 0
    print(n, "edges", m, "cap", cap, "tops", tops)
    return nz, tops


if __name__ == "__main__":
    article = Path(__file__).with_name("README.md").read_text()
    assert re.findall(r"^edges   (.*)$", article, re.M) == [SQUARE, CYCLE]
    square()
    cycles()
    projection()
    small()
    witness(G52, 52, 11, 283)
    witness(G60, 60, 12, 349)
