"""Replay the full order-177 projection after the third deletion.

Read the endpoint proofs, rebuild each rational mixture, then reconstruct
all prices and check the integer score, H and H+A splits. No solver is used.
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
from search_second177 import REJECT, mix, read_pair, first_state
from search_z177 import (assignments, render, SOURCE, archived, crossing, mass,
                         light, support, validate)

HERE = Path(__file__).parent
CUTS = HERE / "third_cuts177.json"
TABLE = HERE / "third177.csv"
RANGES = HERE / "third_ranges177.csv"


def block_text(block):
    text = """import ThirdProfile177

namespace Erdos151.Cap21.Limit.StepThree
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, (v, w, pair) in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Third{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            root = "⟨19,2,0,19,true⟩" if k in (1, 21, 26) else f"(First.root ⟨{flags}⟩)"
            text += f"""theorem third{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    {root} {state_text(v)} {state_text(w)} := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms third{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.StepThree\n"

def state_text(v):
    m, b, a, q, e, B = v
    return f"⟨⟨{m},{b},{a},{q},true⟩,{e},{B}⟩"


def grade(x):
    return 3*x[4]+2*x[5]-26


def ordered(rows, den, root, second, third=None):
    """Reserve copies consecutively, including duplicate and tied states."""
    assert mass(rows)[root[:4]] >= den
    assert root[4:] == (root[3]-8, root[1])
    pool = Counter()
    for n, role, x, _ in rows:
        if role == "pre":
            pool[tuple(x[:6])] += n
    assert sum(pool.values()) == 35*den

    def reserve(x):
        assert grade(x) == max(grade(s) for s, n in pool.items() if n)
        pool[x] -= den
        assert pool[x] >= 0

    reserve(root)
    used = second[1]-second[5]
    assert 0 <= used <= min(1, root[2], second[2])
    reserve(second)
    top = max(grade(x) for x, n in pool.items() if n)
    available = min(1, root[2]-used) + min(1, second[2]-used)
    good = {x for x, n in pool.items() if grade(x) == top and n >= den and x[1]-x[5] <= available}
    if third is not None:
        assert third in good
        reserve(third)
    return bool(good)


def endpoints():
    """Recover the exact selected states and all four integer quantities."""
    for file in sorted(SOURCE.glob("ThirdBlock*_177.lean")):
        text = file.read_text()
        block = []
        for label in re.finditer(r"theorem thirdTop(\d+) : Fixed ⟨(\d+),(\d+)⟩ ⟨(true|false),(true|false)⟩"
                                 r" (\d+) (\d+) (\d+) ([01])\n    (.*) := by", text):
            k, i, j, h, a, top, high = map(int, label.group(1, 2, 3, 6, 7, 8, 9))
            code = "".join("1" if flag == "true" else "0" for flag in label.group(4, 5))
            assert int(code[1]) == high
            v, w = [tuple(map(int, state)) for state in re.findall(
                r"⟨⟨(\d+),(\d+),(\d+),(\d+),true⟩,(\d+),(\d+)⟩", label[10])]
            pair = []
            for name, x in [("Top", top), ("Zero", 0)][:1+int(top > 0)]:
                tag = f"Third{name}{k}_177"
                den = int(re.search(rf"\(D:=(\d+)\) \(L:={tag}Hosts\)", text).group(1))
                rows = archived(file.stem, tag)
                assert den > 0 and crossing(rows) == den*x
                pair.append((code, (i, j), h, h+a, x, den, rows))
            block.append((k, (v, w, pair)))
            yield block[-1]
        assert block and block_text(block) == text


def witnesses(write=False):
    content = io.StringIO()
    dest = csv.writer(content, lineterminator="\n")
    dest.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "X", "attained",
                   "min_Z", "witness_H", "witness_A", "first_state", "second_state", "third_state",
                   "denominator", "zero_proof", "top_proof", "first_excluded_X"])
    ranges = io.StringIO()
    branch_rows = csv.writer(ranges, lineterminator="\n")
    branch_rows.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                          "prior_max_X", "min_X", "max_X", "attained_count",
                          "excluded_count", "first_excluded_X", "top_proof"])
    total = Counter()
    seen = set()
    old_failures = count = branches = 0
    cuts = {}
    ends = []
    archive = dict(endpoints())
    assert len(archive) == 110
    for k, ((f, p), (mx, h, a, *_)) in enumerate(assignments(), 1):
        prior = mx-int((f, p, mx) in REJECT)
        if prior < 0:
            continue
        _, t, prev = read_pair(f"SecondBlock{(k+1)//2:02d}_177", k, (f, p), prior, h, a)
        top = -1
        if k in archive:
            v, w, pair = archive.pop(k)
            code, branch, h, size, top = pair[0][:5]
            assert (code, branch) == (f, p) and 0 <= top <= prior
            root = (19, 2, 0, 19, 11, 2) if k in (1, 21, 26) else first_state(f)
            flags = tuple("true" if bit == "1" else "false" for bit in f)
            ends.append(lean((flags, p, top)))
            a = size-h
            branches += 1
            count += len(pair)
        if top < prior:
            cuts[f, p] = top+1
        branch_rows.writerow([*f, *p, prior, 0 if top >= 0 else "", top if top >= 0 else "",
                              top+1, prior-top, cuts.get((f, p), ""),
                              f"thirdTop{k}" if top >= 0 else ""])
        for x in range(prior+1):
            d, old = mix(prev[-1][-2:], prev[0][-2:], prior, x)
            old_success = ordered(old, d, first_state(f), (12, 9, t, 12, 4, 9))
            assert not old_success or x <= top
            old_failures += not old_success
            assert (f, p, x) not in seen
            seen.add((f, p, x))
            if x > top:
                dest.writerow([*f, *p, x, 0] + [""]*9 + [top+1])
                continue
            den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            ordered(rows, den, root, v, w)
            assert all(n > 0 for n, *_ in rows)
            assert light(rows) == a*den and crossing(rows) == x*den
            assert support(rows)[:2] == (h*den, int(f[1])*den)
            validate(rows, den, p, f, True)
            zero = "Zero" if top else "Top"
            states = [" ".join(map(str, state)) for state in (root, v, w)]
            dest.writerow([*f, *p, x, 1, f[1], h, a, *states, den, f"third{zero}{k}",
                           f"thirdTop{k}", cuts.get((f, p), "")])
            total[f] += 1
    assert not archive and len(seen) == 2266 and len(cuts) == 56
    assert (count, branches, old_failures) == (218, 110, 2158)
    assert total == {"00": 223, "01": 246, "10": 764, "11": 894}
    summary = (SOURCE / "ThirdGrid177.lean").read_text().split("def thirdEnds : List Point := [")[1]
    assert summary.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(ends)
    if write:
        TABLE.write_text(content.getvalue())
        RANGES.write_text(ranges.getvalue())
    assert RANGES.read_text() == ranges.getvalue()
    assert TABLE.read_text() == content.getvalue()
    print("177 third deletion, prior assignments failing after reservation", old_failures)
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on", branches, "branches")
    return cuts


def quotes(data, text):
    """Recover ordinary and signed first/second/third score bounds over every host."""
    reused = [0, 2, 3, 6, 25, 31, 32, 50]
    for index, old in enumerate(plans(data)):
        if index in reused:
            k = reused.index(index)
            assert f"def quote{k} : Quote := ⟨r{index},⟨0,0,0,0,0,0⟩⟩" in text
            yield *old, 0, 15, 0
    grid = PairedDomain(21, 177)
    score, first = domain(data)
    A, T, eq, n, roles, states, tags = extend(data, True, "11")[0]
    assert n == 140 and len(roles) == 247379
    A[406] = tags[:, 0]
    current = 3*states[:, 4]+2*states[:, 5]-26
    allowed = {25, 27, 45, 70, 72, 124, 125, 134, 136, 140, 289, 290, 293, 297, 298,
               311, 327, 357, 381, 404, 405, 406} | set(range(145, 289))
    source = (SOURCE/"ThirdPlans.lean").read_text()
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 65
    for k, (lo, hi, low, high, pos, neg, second, raw) in enumerate(cuts):
        assert -20 <= lo <= hi <= 13 and low in (0, 2, 3, 4) and high in (2, 3, 4, 15)
        assert all(type(u) is int for u in (second, pos, neg)) and neg <= 0 <= pos
        assert (not pos or low > 0) and (not neg or high < 15)
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and type(v) is int and i in allowed and
                   (v > 0 or eq[i] or i in (136, 404)) for i, v in raw)
        weights = dict(raw)
        w = [weights.get(i, 0) for i in range(len(A))]
        assert w[406] > 0 and w[296] == 0
        ix = np.flatnonzero(w)
        part = A[ix]
        bound = max(-int(part.min()), int(part.max()))*sum(map(abs, w))
        assert 4*(bound+pos-neg+abs(second)) < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ part
        stamped = val + pos*(current >= low)+neg*(current >= high)+second*(current >= 4)
        top = [int(val[(roles == i) & (score <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        charged = int(stamped[(roles == 1) & (score <= hi)].max())
        starts = first & (score >= lo) & (score <= hi)
        credit = charged-int(stamped[starts].max())
        assert credit >= 0
        top[1] = max(top[1], credit+int(val[starts].max()))
        rebate = top[1]-charged
        bonus = 3*pos + 2*neg + second*(2 if second > 0 else 1) + 35*rebate
        plan = price(w, top, lo, hi, credit, grid)
        assert f"def plan{k} : Plan := "+lean(plan) in source
        a, b = costs(w, grid)
        assert f"def caps{k} : Caps := ⟨plan{k},\n  {a},\n  {b}⟩" in source
        a, b = trajectory(w)
        assert f"def fast{k} : Fast := ⟨caps{k},\n  {a},\n  {b}⟩" in source
        signed = (SOURCE/f"ThirdSigned{k//4}.lean").read_text()
        assert f"def charge{k} : Charge := ⟨{low},{high},{pos},{neg},{second},{rebate}⟩" in signed
        row = affine(w, top, lo, hi, credit+bonus, T[0])
        assert f"def quote{k+8} : Quote := ⟨{lean(row)},charge{k}⟩" in text
        delta = credit + bonus - sum(v*c for v, c in zip(top, (58, 35, 1, 83)))
        yield row, w, T, delta, low if pos else 0, high if neg else 15, second


def exclude(cuts):
    text = (SOURCE/"ThirdQuotes.lean").read_text()
    blocked = (SOURCE / "ThirdBounds177.lean").read_text().split("def blocked : List Point := [")[1]

    def point(f, p, x):
        flags = tuple("true" if bit == "1" else "false" for bit in f)
        return lean((flags, p, x))

    assert blocked.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(
        point(f, p, x) for (f, p), x in cuts.items())
    rates = list(quotes(matrix(), text))
    assert len(rates) == 73
    lines = text.split("def rejected : List (Point × ℕ × List Step) := [\n")[1].split("]\n\n")[0].splitlines()
    gaps = []
    used = set()
    for line, ((f, p), x) in zip(lines, cuts.items(), strict=True):
        split = {("10", (1, 7)): 7, ("11", (1, 6)): 5}.get((f, p), 0)
        steps = [tuple(map(int, t)) for t in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", line)]
        flags = tuple("true" if bit == "1" else "false" for bit in f)
        assert line.strip().removesuffix(",") == lean(((flags, p, x), split, steps))

        def gap(i, cut, right):
            row, w, T, delta, low, high_at, second = rates[i]
            lo, hi, high, base, u, v, fringe, rate, fee = row
            if not lo <= score <= hi or (high == "true" and f[1] == "0"):
                return None
            if (fringe < 0 and f[0] == "1" and cap >= 0) or (right and rate < 0):
                return None
            if not low <= third < high_at or (second and large != (second > 0)):
                return None
            size = cut+1 if right else cut if rate < 0 else 0
            h = -cap if fringe < 0 and cap < 0 else max(cap, minimum(f, p))
            target = list(map(int, T[GRID.index(p)]))
            target[136], target[404], target[405], target[406] = size, h, int(f[1]), x
            direct = sum(t*a for t, a in zip(target, w)) + delta
            assert direct == base+u*p[0]+v*p[1]+fringe*h+rate*size+fee*x
            return direct

        for score in range(-20, 14 if f[1] == "1" else 12):
            for large in (False, True):
                for third in range(1, 5):
                    for cap in (-split, split+1) if split else (0,):
                        for i, j, cut in steps:
                            a, b = gap(i, cut, False), gap(j, cut, True)
                            if a is not None and b is not None and min(a, b) > 0:
                                gaps.append(min(a, b))
                                used.update((i, j))
                                break
                        else:
                            raise AssertionError((f, p, x, score, large, third, cap))
    assert (len(used), len(gaps), min(gaps)) == (73, 15168, 24242)
    print("Full-domain exclusions at", len(cuts), "thresholds,", len(used), "prices,",
          len(gaps), "score/count cases, minimum scaled gap", min(gaps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exclude(witnesses())
