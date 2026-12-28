"""Replay the full order-177 projection after the fourth deletion.

Read the endpoint proofs, rebuild each rational mixture, then reconstruct
all prices and check the integer score, H and H+A splits. No solver is used.
"""
from collections import Counter
import csv
import io
import json
from itertools import combinations_with_replacement
from pathlib import Path
import re

import numpy as np

from search_maximum177 import (GRID, PairedDomain, affine, costs, domain, extend,
                               lean, matrix, minimum, plans, price, trajectory)
from search_second177 import mix, first_state
from search_third177 import endpoints as previous, grade
from search_z177 import (render, SOURCE, archived, crossing, mass,
                         light, support, validate)

HERE = Path(__file__).parent
CUTS = HERE / "fourth_cuts177.json"
TABLE = HERE / "fourth177.csv"
RANGES = HERE / "fourth_ranges177.csv"


def block_text(block):
    text = """import FourthProfile177

namespace Erdos151.Cap21.Limit.StepFour
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, (z, v, w, t, pair) in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Fourth{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            root = f"⟨{z[0]},{z[1]},{z[2]},{z[3]},true⟩"
            text += f"""theorem fourth{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    {root} {state_text(v)} {state_text(w)} {state_text(t)} := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms fourth{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.StepFour\n"


def state_text(v):
    m, b, a, q, e, B = v
    return f"⟨⟨{m},{b},{a},{q},true⟩,{e},{B}⟩"


def ordered(rows, den, root, second, third, fourth=None):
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
    assert third in good
    reserve(third)
    prior = third[1]-third[5]
    assert 0 <= prior <= third[2]
    top = max(grade(x) for x, n in pool.items() if n)
    choices = set()
    for i in (0, 1):
        j = prior-i
        left = root[2]-used-i, second[2]-used-j, third[2]-prior
        if 0 <= j <= 1 and min(left) >= 0:
            budget = sum(min(1, b) for b in left)
            choices.update(x for x, n in pool.items()
                           if n >= den and grade(x) == top and x[1]-x[5] <= budget)
    if fourth is not None:
        assert fourth in choices
        reserve(fourth)
    return bool(choices)


def endpoints():
    """Recover the exact selected states and all four integer quantities."""
    for file in sorted(SOURCE.glob("FourthBlock*_177.lean")):
        text = file.read_text()
        block = []
        for label in re.finditer(r"theorem fourthTop(\d+) : Fixed ⟨(\d+),(\d+)⟩ ⟨(true|false),(true|false)⟩"
                                 r" (\d+) (\d+) (\d+) ([01])\n    (.*) := by", text):
            k, i, j, h, a, top, high = map(int, label.group(1, 2, 3, 6, 7, 8, 9))
            code = "".join("1" if flag == "true" else "0" for flag in label.group(4, 5))
            assert int(code[1]) == high
            m, b, active, q = map(int, re.match(r"⟨(\d+),(\d+),(\d+),(\d+),true⟩", label[10]).groups())
            root = m, b, active, q, q-8, b
            v, w, t = [tuple(map(int, state)) for state in re.findall(
                r"⟨⟨(\d+),(\d+),(\d+),(\d+),true⟩,(\d+),(\d+)⟩", label[10])]
            pair = []
            for name, x in [("Top", top), ("Zero", 0)][:1+int(top > 0)]:
                tag = f"Fourth{name}{k}_177"
                den = int(re.search(rf"\(D:=(\d+)\) \(L:={tag}Hosts\)", text).group(1))
                rows = archived(file.stem, tag)
                assert den > 0 and crossing(rows) == den*x
                pair.append((code, (i, j), h, h+a, x, den, rows))
            block.append((k, (root, v, w, t, pair)))
            yield block[-1]
        assert block and block_text(block) == text


def witnesses(write=False):
    content = io.StringIO()
    dest = csv.writer(content, lineterminator="\n")
    dest.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "X", "attained",
                   "min_Z", "witness_H", "witness_A", "first_state", "second_state", "third_state", "fourth_state",
                   "denominator", "zero_proof", "top_proof", "first_excluded_X"])
    ranges = io.StringIO()
    branch_rows = csv.writer(ranges, lineterminator="\n")
    branch_rows.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                          "prior_max_X", "min_X", "max_X", "attained_count",
                          "excluded_count", "first_excluded_X", "top_proof"])
    total = Counter()
    seen = set()
    old_failures = count = branches = 0
    old_gaps = Counter()
    cuts = {}
    ends = []
    archive = dict(endpoints())
    assert len(archive) == 109
    for k, (second, third, prev) in sorted(previous()):
        f, p, h, size, prior = prev[0][:5]
        original = (19, 2, 0, 19, 11, 2) if k in (1, 21, 26) else first_state(f)
        top = -1
        if k in archive:
            root, v, w, t, pair = archive.pop(k)
            code, branch, h, size, top = pair[0][:5]
            assert (code, branch) == (f, p) and 0 <= top <= prior
            flags = tuple("true" if bit == "1" else "false" for bit in f)
            ends.append(lean((flags, p, top)))
            a = size-h
            branches += 1
            count += len(pair)
        if top < prior:
            cuts[f, p] = top+1
        branch_rows.writerow([*f, *p, prior, 0 if top >= 0 else "", top if top >= 0 else "",
                              top+1, prior-top, cuts.get((f, p), ""),
                              f"fourthTop{k}" if top >= 0 else ""])
        for x in range(prior+1):
            d, old = mix(prev[-1][-2:], prev[0][-2:], prior, x)
            old_success = ordered(old, d, original, second, third)
            bad = tuple(g for g in range(2, 7)
                        if 3*d < sum(n for n, role, state, _ in old
                                     if role == "pre" and grade(state) >= g) < 4*d)
            old_gaps[bad] += 1
            assert old_success == (not bad)
            assert not old_success or x <= top
            old_failures += not old_success
            assert (f, p, x) not in seen
            seen.add((f, p, x))
            if x > top:
                dest.writerow([*f, *p, x, 0] + [""]*10 + [top+1])
                continue
            den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            ordered(rows, den, root, v, w, t)
            assert all(n > 0 for n, *_ in rows)
            assert light(rows) == a*den and crossing(rows) == x*den
            assert support(rows)[:2] == (h*den, int(f[1])*den)
            validate(rows, den, p, f, True)
            zero = "Zero" if top else "Top"
            states = [" ".join(map(str, state)) for state in (root, v, w, t)]
            dest.writerow([*f, *p, x, 1, f[1], h, a, *states, den, f"fourth{zero}{k}",
                           f"fourthTop{k}", cuts.get((f, p), "")])
            total[f] += 1
    assert not archive and len(seen) == 2127 and len(cuts) == 92
    assert old_gaps == {(): 142, (2,): 50, (2, 3): 470, (2, 3, 4): 1465}
    assert (count, branches, old_failures) == (214, 109, 1985)
    assert total == {"00": 209, "01": 213, "10": 705, "11": 740}
    summary = (SOURCE / "FourthGrid177.lean").read_text().split("def fourthEnds : List Point := [")[1]
    assert summary.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(ends)
    if write:
        TABLE.write_text(content.getvalue())
        RANGES.write_text(ranges.getvalue())
    assert RANGES.read_text() == ranges.getvalue()
    assert TABLE.read_text() == content.getvalue()
    print("177 fourth deletion, prior assignments failing after reservation", old_failures)
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on", branches, "branches")
    return cuts


def quotes(data, text):
    """Recover the six signed preliminary indicators over every host."""
    reused = [1, 3, 4, 30, 31, 32]
    for index, old in enumerate(plans(data)):
        if index in reused:
            k = reused.index(index)
            assert f"def quote{k} : Quote := ⟨r{index},⟨0,0,0,0,0,0,0⟩⟩" in text
            yield *old, [0]*6
    grid = PairedDomain(21, 177)
    score, first = domain(data)
    A, T, eq, n, roles, states, tags = extend(data, True, "11")[0]
    assert n == 140 and len(roles) == 247379
    A[406] = tags[:, 0]
    current = 3*states[:, 4]+2*states[:, 5]-26
    allowed = {25, 27, 45, 70, 72, 124, 125, 134, 136, 140, 289, 290, 293, 297, 298,
               311, 327, 357, 381, 404, 405, 406} | set(range(145, 289))
    source = (SOURCE/"FourthPlans.lean").read_text()
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 137
    for k, (lo, hi, stamps, raw) in enumerate(cuts):
        assert -20 <= lo <= hi <= 13
        assert len(stamps) == 6 and all(type(u) is int for u in stamps)
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and type(v) is int and i in allowed and
                   (v > 0 or eq[i] or i in (136, 404)) for i, v in raw)
        weights = dict(raw)
        w = [weights.get(i, 0) for i in range(len(A))]
        assert w[406] > 0 and w[296] == 0
        ix = np.flatnonzero(w)
        part = A[ix]
        bound = max(-int(part.min()), int(part.max()))*sum(map(abs, w))
        assert 4*(bound+sum(map(abs, stamps))) < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ part
        stamped = val.copy()
        for g, weight in enumerate(stamps[:5], 2):
            stamped += weight*(current >= g)
        stamped += stamps[5]*((current >= 4) & (states[:, 2] >= 4))
        top = [int(val[(roles == i) & (score <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        charged = int(stamped[(roles == 1) & (score <= hi)].max())
        starts = first & (score >= lo) & (score <= hi)
        credit = charged-int(stamped[starts].max())
        assert credit >= 0
        top[1] = max(top[1], credit+int(val[starts].max()))
        rebate = top[1]-charged
        bonus = 35*rebate
        plan = price(w, top, lo, hi, credit, grid)
        assert f"def plan{k} : Plan := "+lean(plan) in source
        a, b = costs(w, grid)
        assert f"def caps{k} : Caps := ⟨plan{k},\n  {a},\n  {b}⟩" in source
        a, b = trajectory(w)
        assert f"def fast{k} : Fast := ⟨caps{k},\n  {a},\n  {b}⟩" in source
        signed = (SOURCE/f"FourthSigned{k//4}.lean").read_text()
        charge = lean(tuple(stamps+[rebate]))
        assert f"def charge{k} : Charge := {charge}" in signed
        row = affine(w, top, lo, hi, credit+bonus, T[0])
        assert f"def quote{k+6} : Quote := ⟨{lean(row)},{charge}⟩" in text
        delta = credit + bonus - sum(v*c for v, c in zip(top, (58, 35, 1, 83)))
        yield row, w, T, delta, stamps


def exclude(cuts):
    text = (SOURCE/"FourthQuotes.lean").read_text()
    blocked = (SOURCE / "FourthBounds177.lean").read_text().split("def blocked : List Point := [")[1]

    def point(f, p, x):
        flags = tuple("true" if bit == "1" else "false" for bit in f)
        return lean((flags, p, x))

    assert blocked.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(
        point(f, p, x) for (f, p), x in cuts.items())
    rates = list(quotes(matrix(), text))
    assert len(rates) == 143
    tree_text = text.split("def rejected : List (Point × List Tree) := [\n")[1].split("]\n\n")[0]
    lines = iter(tree_text.splitlines())
    gaps = []
    used = set()
    leaves = groups = forks = cases = 0

    # Use explicit vectors, independently of Lean's simultaneous interval updates.
    domain = [v[::-1]+(a,) for v in combinations_with_replacement(range(5), 5)
              for a in range(v[2]+1)]
    assert len(domain) == 378

    for (f, p), x in cuts.items():
        assert next(lines).strip() == "⟨"+point(f, p, x)+",["

        def step(token, cap, box):
            nonlocal leaves
            i, j, cut = map(int, token.split(","))
            leaves += 1
            for right, index in enumerate((i, j)):
                used.add(index)
                row, w, targets, delta, stamps = rates[index]
                lo, hi, high, base, u, v, fringe, rate, fee = row
                assert lo <= (-20 if score == 6 else score) and score <= hi
                assert high == "false" or f[1] == "1"
                assert fringe >= 0 or f[0] == "0" or cap < 0
                assert not right or rate >= 0
                size = cut+1 if right else cut if rate < 0 else 0
                h = -cap if fringe < 0 and cap < 0 else max(cap, minimum(f, p))
                target = list(map(int, targets[GRID.index(p)]))
                target[136], target[404], target[405], target[406] = size, h, int(f[1]), x
                direct = sum(t*a for t, a in zip(target, w)) + delta
                assert direct == base+u*p[0]+v*p[1]+fringe*h+rate*size+fee*x
                worst = 0
                for col, weight in enumerate(stamps):
                    if not weight:
                        continue
                    values = [counts[col] for counts in box]
                    assert col == 5 or weight >= 0 or max(values) < 4
                    assert col != 5 or max(counts[2] for counts in box) < 4
                    worst += min(weight*n for n in values)
                assert direct+worst > 0
                gaps.append(direct+worst)

        def visit(tokens, box):
            nonlocal forks
            assert box
            op = next(tokens)
            if op == ".leaf":
                step(next(tokens), 0, box)
            elif op == ".fringe":
                j = int(next(tokens))
                assert j > 0
                step(next(tokens), -j, box)
                step(next(tokens), j+1, box)
            else:
                assert op == ".fork"
                forks += 1
                axis = [".two", ".three", ".four", ".five", ".six", ".wide"].index(next(tokens))
                j = int(next(tokens))
                visit(tokens, [b for b in box if b[axis] <= j])
                visit(tokens, [b for b in box if b[axis] > j])

        last = 13 if f[1] == "1" else 11
        for score in range(6, last+1):
            groups += 1
            cases += len(domain)*(27 if score == 6 else 1)
            line = next(lines)
            assert ("]⟩" in line) == (score == last)
            tokens = iter(re.findall(r"\.[a-z]+|\d+(?:,\d+,\d+)?", line))
            visit(tokens, domain)
            assert next(tokens, None) is None
    assert next(lines, None) is None
    assert (len(used), groups, forks, leaves, cases, min(gaps)) == (143, 668, 1022, 1693, 1156680, 26066)
    print("Full-domain exclusions at", len(cuts), "thresholds,", len(used), "prices,",
          groups, "first-score bands,", forks, "count splits,", leaves, "step pairs,",
          cases, "score/count cases, minimum scaled gap", min(gaps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exclude(witnesses())
