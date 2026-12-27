"""Replay the entire order-177 table after reserving two ordered units.

No solver is used. Read the Lean endpoints, check every mixture, rebuild
the full-domain price columns and verify both sides of each integer split.
"""
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re

import numpy as np

from search_maximum177 import (GRID, PairedDomain, affine, costs, domain, extend,
                               lean, matrix, minimum, plans, price, trajectory)
from search_z177 import (assignments, render, SOURCE, archived, crossing, mass,
                         ROOTS, light, support, scaled, validate)

HERE = Path(__file__).parent
CUTS = HERE / "second_cuts177.json"
TABLE = HERE / "second177.csv"
# Thresholds for the preliminary scores, shifted by 26 as in the grid.
REJECT = {("00", (10, 10), 0): 4, ("01", (1, 1), 29): 5,
          ("01", (4, 4), 32): 5, ("10", (10, 10), 2): 4, ("11", (2, 5), 25): 5}


def block_text(block):
    text = """import SecondProfile177

namespace Erdos151.Cap21.Limit.StepTwo
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, t, pair in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Second{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            text += f"""theorem second{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    (First.root ⟨{flags}⟩) ⟨⟨12,9,{t},12,true⟩,4,9⟩ := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms second{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.StepTwo\n"


def first_state(f):
    m, b, a, q = ROOTS[f[1]]
    return m, b, a, q, q-8, b


def seconds(f, den, rows):
    """Pool identical states only. Reserve a unit even in a score tie."""
    root = first_state(f)
    assert mass(rows)[root[:4]] >= den
    pool = Counter()
    for n, role, x, _ in rows:
        if role == "pre":
            pool[tuple(x[:6])] += n
    assert sum(pool.values()) == 35*den
    pool[root] -= den
    assert pool[root] >= 0

    def score(x):
        return 3*x[4]+2*x[5]

    top = max(score(x) for x, n in pool.items() if n)
    assert top <= score(root)
    return {x for x, n in pool.items() if score(x) == top and n >= den
            and x[1]-x[5] <= min(1, root[2])}


def mix(left, right, top, x):
    d, a = left[:2]
    e, b = right[:2]
    if not top:
        assert not x
        return d, a
    return d*e*top, scaled(a, e*(top-x))+scaled(b, d*x)


def read_pair(module, k, key, top, h, a):
    code, p = key
    rec = []
    text = (SOURCE/f"{module}.lean").read_text()
    for name, x in [("Top", top), ("Zero", 0)][:1+int(top > 0)]:
        tag = f"Second{name}{k}_177"
        rows = archived(module, tag)
        den = int(re.search(rf"\(D:=(\d+)\) \(L:={tag}Hosts\)", text).group(1))
        assert den > 0 and crossing(rows) == den*x
        rec.append((code, p, h, h+a, x, den, rows))
    t = int(re.search(rf"theorem secondTop{k} :[^\n]*\n.*⟨12,9,(\d+),12,true⟩", text).group(1))
    assert t in (3, 4)
    return k, t, rec


def witnesses(write=False):
    content = io.StringIO()
    dest = csv.writer(content, lineterminator="\n")
    dest.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "X",
                   "attained", "min_Z", "witness_H", "witness_A", "second_active_bare",
                   "denominator", "zero_proof", "top_proof", "exclusion_threshold"])
    total = Counter()
    seen = set()
    old_failures = count = branches = 0
    prior = list(assignments())
    for start in range(0, len(prior), 2):
        block = []
        module = f"SecondBlock{start//2+1:02d}_177"
        for k, (key, (mx, h, a, lo, hi)) in enumerate(prior[start:start+2], start+1):
            f, p = key
            top = mx-int((f, p, mx) in REJECT)
            if top >= 0:
                block.append(read_pair(module, k, key, top, h, a))
                _, t, pair = block[-1]
                branches += 1
                count += len(pair)
            for x in range(mx+1):
                old_failures += not seconds(f, *mix(lo, hi, mx, x))
                assert (f, p, x) not in seen
                seen.add((f, p, x))
                if x > top:
                    dest.writerow([*f, *p, x, 0, "", "", "", "", "", "", "", REJECT[f, p, x]])
                    continue
                den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
                assert (12, 9, t, 12, 4, 9) in seconds(f, den, rows)
                assert all(w > 0 for w, *_ in rows)
                assert light(rows) == a*den and crossing(rows) == x*den
                assert support(rows)[:2] == (h*den, int(f[1])*den)
                validate(rows, den, p, f, True)
                zero = "Zero" if top else "Top"
                dest.writerow([*f, *p, x, 1, f[1], h, a, t, den, f"second{zero}{k}",
                               f"secondTop{k}", ""])
                total[f] += 1
        assert block_text(block) == (SOURCE/f"{module}.lean").read_text()
    assert len(seen) == 2271 and REJECT.keys() <= seen
    assert (count, branches, old_failures) == (240, 121, 1882)
    assert total == {"00": 237, "01": 247, "10": 861, "11": 921}
    if write:
        TABLE.write_text(content.getvalue())
    assert TABLE.read_text() == content.getvalue()
    print("177 second deletion, prior assignments failing after reservation", old_failures)
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on", branches, "branches")


def quotes(data, text):
    """Recover ordinary and signed first/second score bounds over every host."""
    reused = [1, 16, 24, 30, 31, 48]
    for index, old in enumerate(plans(data)):
        if index in reused:
            k = reused.index(index)
            assert f"def quote{k} : Quote := ⟨r{index},⟨0,0,0⟩⟩" in text
            yield *old, 0, 0
    grid = PairedDomain(21, 177)
    score, first = domain(data)
    A, T, eq, n, roles, states, tags = extend(data, True, "11")[0]
    assert n == 140 and len(roles) == 247379
    A[406] = tags[:, 0]
    current = 3*states[:, 4]+2*states[:, 5]-26
    allowed = {25, 27, 45, 70, 72, 124, 125, 134, 136, 140, 289, 290, 293, 297, 298,
               311, 327, 357, 381, 404, 405, 406} | set(range(145, 289))
    source = (SOURCE/"SecondPlans.lean").read_text()
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 11
    for k, (lo, hi, threshold, stamp, raw) in enumerate(cuts):
        assert -20 <= lo <= hi <= 13 and threshold in (4, 5) and type(stamp) is int
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and type(v) is int and i in allowed and
                   (v > 0 or eq[i] or i in (136, 404)) for i, v in raw)
        weights = dict(raw)
        w = [weights.get(i, 0) for i in range(len(A))]
        assert w[406] > 0 and w[296] == 0
        ix = np.flatnonzero(w)
        part = A[ix]
        bound = max(-int(part.min()), int(part.max()))*sum(map(abs, w))
        assert 4*(bound+abs(stamp)) < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ part
        stamped = val + stamp*(current >= threshold)
        top = [int(val[(roles == i) & (score <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        charged = int(stamped[(roles == 1) & (score <= hi)].max())
        starts = first & (score >= lo) & (score <= hi)
        credit = charged-int(stamped[starts].max())
        assert credit >= 0
        top[1] = max(top[1], credit+int(val[starts].max()))
        rebate = top[1]-charged
        bonus = stamp*(2 if stamp > 0 else 1) + 35*rebate
        plan = price(w, top, lo, hi, credit, grid)
        assert f"def plan{k} : Plan := "+lean(plan) in source
        a, b = costs(w, grid)
        assert f"def caps{k} : Caps := ⟨plan{k},\n  {a},\n  {b}⟩" in source
        a, b = trajectory(w)
        assert f"def fast{k} : Fast := ⟨caps{k},\n  {a},\n  {b}⟩" in source
        signed = (SOURCE/f"SecondSigned{k//4}.lean").read_text()
        assert f"def charge{k} : Charge := ⟨{threshold},{stamp},{rebate}⟩" in signed
        row = affine(w, top, lo, hi, credit+bonus, T[0])
        assert f"def quote{k+6} : Quote := ⟨{lean(row)},charge{k}⟩" in text
        delta = credit + bonus - sum(v*c for v, c in zip(top, (58, 35, 1, 83)))
        yield row, w, T, delta, threshold, stamp


def exclude():
    text = (SOURCE/"SecondQuotes.lean").read_text()
    rates = list(quotes(matrix(), text))
    assert len(rates) == 17
    lines = text.split("def rejected : List (Point × ℤ × List Step) := [\n")[1].split("]\n\n")[0].splitlines()
    gaps = []
    used = set()
    for line, ((f, p, x), threshold) in zip(lines, REJECT.items(), strict=True):
        steps = [tuple(map(int, t)) for t in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", line)]
        flags = tuple("true" if bit == "1" else "false" for bit in f)
        assert line.strip().removesuffix(",") == lean(((flags, p, x), threshold, steps))

        def gap(i, cut, right):
            row, w, T, delta, t, stamp = rates[i]
            lo, hi, high, base, u, v, fringe, rate, fee = row
            if not lo <= score <= hi or (high == "true" and f[1] == "0"):
                return None
            if (fringe < 0 and f[0] == "1") or (right and rate < 0):
                return None
            if stamp and (t != threshold or large != (stamp > 0)):
                return None
            size = cut+1 if right else cut if rate < 0 else 0
            h = minimum(f, p)
            target = list(map(int, T[GRID.index(p)]))
            target[136], target[404], target[405], target[406] = size, h, int(f[1]), x
            direct = sum(t*a for t, a in zip(target, w)) + delta
            assert direct == base+u*p[0]+v*p[1]+fringe*h+rate*size+fee*x
            return direct

        for score in range(-20, 14 if f[1] == "1" else 12):
            for large in (False, True):
                for i, j, cut in steps:
                    a, b = gap(i, cut, False), gap(j, cut, True)
                    if a is not None and b is not None and min(a, b) > 0:
                        gaps.append(min(a, b))
                        used.update((i, j))
                        break
                else:
                    raise AssertionError((f, p, x, score, large))
    assert len(used) == 17 and len(gaps) == 332 and min(gaps) == 179785
    print("Full-domain exclusions", len(REJECT), "pairs,", len(used), "prices,",
          len(gaps), "score cases, minimum scaled gap", min(gaps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    witnesses()
    exclude()
