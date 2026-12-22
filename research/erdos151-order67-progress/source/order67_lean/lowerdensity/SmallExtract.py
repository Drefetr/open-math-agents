"""Regenerate the small-link clauses from TenPrice.py. No solver is used."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30"
sys.path.insert(0, str(SOURCE))
import TenPrice as tp


def bitset(points):
    return sum(1 << i for i in points)


def bad_masks(rows):
    n = len(rows)
    sizes = [x.bit_count() for x in rows]
    cap = 488 + 1680 * (n - 8)
    for m in reversed(range(1 << n)):
        charge = sum(tp.PRICE[p][(rows[i] & m).bit_count()] for i, p in enumerate(sizes)
                     if p <= 4 and bool(m & (1 << i)) == (n == 8))
        score = 52 * sum(sizes) + (-charge if n == 8 else charge)
        if score > cap:
            yield m


def minimum_cover(bad, sources):
    """Minimum number of clauses among the generated alternatives on this matrix."""
    choices = sorted(sources, key=lambda c: (c.bit_count(), c))
    bans = {c: bitset(i for i, m in enumerate(bad) if not m & c) for c in choices}
    options = {i: [c for c in choices if not m & c] for i, m in enumerate(bad)}

    def cost(result):
        return len(result), sum(c.bit_count() for c in result), result

    @lru_cache(None)
    def cover(remaining):
        if not remaining:
            return ()
        pivot = min(tp.bits(remaining), key=lambda i: len(options[i]))
        return min(((c,) + cover(remaining & ~bans[c]) for c in options[pivot]), key=cost)

    return sorted(cover((1 << len(bad)) - 1), key=lambda c: (c.bit_count(), c))


def clauses(g, rows, opposite):
    n = len(rows)
    bad = list(bad_masks(rows))
    maximal = []
    for m in bad:
        if not any(m & b == m for b in maximal):
            maximal.append(m)
    sources = {1 << i: "degree" for i, ns in enumerate(g) if len(ns) > n-5}
    if n == 8:
        for i, ns in enumerate(g):
            for x, y in combinations(sorted(ns), 2):
                sources[bitset((i, x, y))] = "diamond"
    else:
        for i, ns in enumerate(g):
            if len(ns) == 4 and not tp.obstruction(4, set(tp.families(g, i, 4)), opposite):
                sources[1 << i] = "endpoint"

    def open_masks():
        return [m for m in maximal if all(m & c for c in sources)]

    left = open_masks()
    for i, ns in enumerate(g):
        for j in sorted(ns):
            c = bitset((i, j))
            if i < j and any(not m & c for m in left) and tp.impossible(g, i, j):
                sources[c] = "triangle"

    left = open_masks()
    if left:
        edges, base = tp.blocked(g)
        blocks = [(bitset(edge), tp.pair_blocks(g, edges, base, *edge)) for edge in edges]

        @lru_cache(None)
        def fails(lights):
            # No use of any edge having an endpoint outside 'lights'.
            required = [b for c, b in blocks if lights & c == c]
            words = set(base)
            while words:
                old = len(words)
                for b in required:
                    tp.sieve(words, *b)
                if len(words) == old:
                    return False
            return True

        for m in left:
            c = ((1 << n) - 1) ^ m
            assert fails(c), (n, rows, m)
            for i in tp.bits(c):
                if fails(c ^ (1 << i)):
                    c ^= 1 << i
            assert c and fails(c)
            sources[c] = "sieve"
    rules = minimum_cover(maximal, sources)
    # The score need not be monotone. Re-test every violating mask.
    assert all(any(not c & m for c in rules) for m in bad)
    return [(c, sources[c]) for c in rules], len(bad), len(maximal)


def generate():
    if not __debug__:
        raise ValueError("Run with assertions enabled")
    tp.L = tp.links()
    assert [len(g) for g in tp.L[:68]] == [8]*7 + [9]*61
    opposite = tp.allroot(tp.L[:7], 4)
    records = []
    totals = {8: Counter(), 9: Counter()}
    for i, g in enumerate(tp.L[:68]):
        rows = [bitset(ns) for ns in g]
        rules, bad, maximal = clauses(g, rows, opposite)
        totals[len(g)].update(kind for _, kind in rules)
        totals[len(g)].update(bad=bad, maximal=maximal, clauses=len(rules))
        records.append((rows, rules))
    assert totals[8] == dict(bad=1324, maximal=103, clauses=65,
                             degree=6, diamond=30, triangle=25, sieve=4)
    assert totals[9] == dict(bad=7956, maximal=2589, clauses=206,
                             degree=4, endpoint=85, triangle=61, sieve=56)
    print(totals)
    return render(records)


def stops(rows, rules):
    if len(rows) != 9:
        return []
    price = [(), (), (77, 77, 44), *tp.PRICE[3:], (0,)*6]
    def limit(m):
        return sum(52 * r.bit_count() + (0 if m >> i & 1 else
                   price[r.bit_count()][(r & m).bit_count()]) for i, r in enumerate(rows))
    keep = []
    for m in sorted(range(512), key=int.bit_count):
        if all(m & c for c, _ in rules) and not any(m & u == u for u in keep) and limit(m) <= 2168:
            keep.append(m)
    return keep


def render(records):
    out = [
        "import order67_lean.lowerdensity.SmallCheck", "",
        "/- Generated by SmallExtract.py. Each clause mask requires a heavy position.",
        "The kernel checks score coverage. Clause validity on graphs is separate. -/",
        "namespace Erdos151.Order67.LowerDensity.Small", "",
        "set_option Elab.async false", "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 8000000", ""]
    for i, (rows, rules) in enumerate(records):
        out.append("-- " + ", ".join(f"{c} {why}" for c, why in rules) if rules else "-- No clauses")
        out.append(f"def link{i} : Case := ⟨{rows}, {[c for c, _ in rules]}, {stops(rows, rules)}⟩")
        out.append(f"theorem ok{i} : check link{i} = true := by decide +kernel")
        out.append("")
    out.append("def cases89 : List Case := [")
    out.append(",\n".join("  " + ", ".join(f"link{i}" for i in range(start, min(start+10, 68)))
                         for start in range(0, 68, 10)) + "]")
    out += ["", "theorem checked : cases89.all check = true := by",
            "  simp only [cases89,List.all_cons,"]
    for start in range(0, 68, 10):
        out.append("    " + ", ".join(f"ok{i}" for i in range(start, min(start+10, 68))) + ",")
    out += ["    List.all_nil,Bool.and_self]", "",
            "end Erdos151.Order67.LowerDensity.Small", ""]
    return "\n".join(out)


if __name__ == "__main__":
    generated = generate()
    target = HERE / "SmallData.lean"
    if sys.argv[1:] == ["--write"]:
        target.write_text(generated, encoding="utf8")
    if generated != target.read_text(encoding="utf8"):
        raise SystemExit("Stale small-link table")
    print("Verified 68 small links")
