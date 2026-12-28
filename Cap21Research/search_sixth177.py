"""Replay the full order-177 projection after the sixth deletion.

Read the ordered endpoint proofs, mix exact integer numerators and test
every prior pair. Enumerate simple bare graphs on the selected vertices
independently of the residual-capacity formulas used by Lean.
"""
from collections import Counter
import csv
import json
import numpy as np

from search_maximum177 import (GRID, PairedDomain, affine, costs, domain, extend,
                               lean, matrix, minimum, plans, price, trajectory)
from functools import lru_cache
import io
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import re

from search_fifth177 import endpoints as previous, grade, mix
from search_z177 import (render, SOURCE, archived, crossing, mass,
                         light, support, validate)

HERE = Path(__file__).parent
CUTS = HERE / "sixth_cuts177.json"
TABLE = HERE / "sixth177.csv"
RANGES = HERE / "sixth_ranges177.csv"


def block_text(block):
    text = """import SixthProfile177

namespace Erdos151.Cap21.Limit.StepSix
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, (z, v, w, t, r, y, pair) in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Sixth{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            root = f"⟨{z[0]},{z[1]},{z[2]},{z[3]},true⟩"
            text += f"""theorem sixth{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    {root} {state_text(v)} {state_text(w)} {state_text(t)} {state_text(r)} {state_text(y)} := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms sixth{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.StepSix\n"


def state_text(v):
    m, b, a, q, e, B = v
    return f"⟨⟨{m},{b},{a},{q},true⟩,{e},{B}⟩"



@lru_cache(None)
def compatible(capacities, losses):
    edges = list(combinations(range(len(losses)), 2))
    for mask in range(1 << len(edges)):
        used = [0]*len(losses)
        incoming = [0]*len(losses)
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                used[i] += 1
                used[j] += 1
                incoming[j] += 1
        if tuple(incoming) == losses and all(u <= c for u, c in zip(used, capacities)):
            return True
    return False


def extensions(rows, den, prefix):
    """Remove one complete copy at each step, even across equal scores."""
    root = prefix[0]
    assert root[4:] == (root[3]-8, root[1])
    assert mass(rows)[root[:4]] >= den
    pool = Counter()
    for n, role, x, _ in rows:
        if role in ("pre", "last", "stay"):
            assert 3*(x[3]-8) + 2*x[1] - 26 <= grade(root)
        if role == "pre":
            pool[tuple(x[:6])] += n
    assert sum(pool.values()) == 35*den
    for state in prefix:
        assert grade(state) == max(grade(s) for s, n in pool.items() if n)
        pool[state] -= den
        assert pool[state] >= 0
    top = max(grade(s) for s, n in pool.items() if n)
    return {s for s, n in pool.items() if n >= den and grade(s) == top and
            compatible(tuple(x[2] for x in (*prefix, s)),
                       tuple(x[1]-x[5] for x in (*prefix, s)))}


def endpoints():
    """Recover the exact selected states and the four integer counts."""
    for file in sorted(SOURCE.glob("SixthBlock*_177.lean")):
        text = file.read_text()
        block = []
        for label in re.finditer(r"theorem sixthTop(\d+) : Fixed ⟨(\d+),(\d+)⟩ ⟨(true|false),(true|false)⟩"
                                 r" (\d+) (\d+) (\d+) ([01])\n    (.*) := by", text):
            k, i, j, h, a, top, high = map(int, label.group(1, 2, 3, 6, 7, 8, 9))
            code = "".join("1" if flag == "true" else "0" for flag in label.group(4, 5))
            assert int(code[1]) == high
            m, b, active, q = map(int, re.match(r"⟨(\d+),(\d+),(\d+),(\d+),true⟩", label[10]).groups())
            root = m, b, active, q, q-8, b
            v, w, t, r, y = [tuple(map(int, state)) for state in re.findall(
                r"⟨⟨(\d+),(\d+),(\d+),(\d+),true⟩,(\d+),(\d+)⟩", label[10])]
            pair = []
            for name, x in [("Top", top), ("Zero", 0)][:1+int(top > 0)]:
                tag = f"Sixth{name}{k}_177"
                den = int(re.search(rf"\(D:=(\d+)\) \(L:={tag}Hosts\)", text).group(1))
                rows = archived(file.stem, tag)
                assert den > 0 and crossing(rows) == den*x
                pair.append((code, (i, j), h, h+a, x, den, rows))
            block.append((k, (root, v, w, t, r, y, pair)))
            yield block[-1]
        assert block and block_text(block) == text


def witnesses(write=False):
    content = io.StringIO()
    dest = csv.writer(content, lineterminator="\n")
    dest.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "X", "attained",
                   "min_Z", "witness_H", "witness_A", "first_state", "second_state", "third_state",
                   "fourth_state", "fifth_state", "sixth_state", "denominator", "zero_proof", "top_proof",
                   "previous_assignment_extends", "first_excluded_X"])
    ranges = io.StringIO()
    branch_rows = csv.writer(ranges, lineterminator="\n")
    branch_rows.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                          "prior_max_X", "min_X", "max_X", "attained_count", "excluded_count",
                          "first_excluded_X", "previous_assignment_failures", "top_proof"])
    total = Counter()
    seen = set()
    old_failures = Counter()
    old_gaps = Counter()
    cuts = {}
    ends = []
    count = 0
    archive = dict(endpoints())
    assert len(archive) == 107
    for k, (*prefix, prev) in sorted(previous()):
        f, p, _, _, prior = prev[0][:5]
        top = -1
        if k in archive:
            *states, sixth, pair = archive.pop(k)
            code, branch, h, size, top = pair[0][:5]
            assert (code, branch) == (f, p) and 0 <= top <= prior
            flags = tuple("true" if bit == "1" else "false" for bit in f)
            ends.append(lean((flags, p, top)))
            a = size-h
            count += len(pair)
        if top < prior:
            cuts[f, p] = top+1
        for x in range(prior+1):
            d, old = mix(prev[-1][-2:], prev[0][-2:], prior, x)
            extends = bool(extensions(old, d, prefix))
            bad = tuple(g for g in range(-20, 14)
                        if 5*d < sum(n for n, role, state, _ in old
                                     if role == "pre" and grade(state) >= g) < 6*d)
            old_gaps[bad] += 1
            assert not extends or (not bad and x <= top)
            old_failures[k] += not extends
            assert (f, p, x) not in seen
            seen.add((f, p, x))
            if x > top:
                dest.writerow([*f, *p, x, 0] + [""]*12 + [0, top+1])
                continue
            den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            assert sixth in extensions(rows, den, states)
            assert all(n > 0 for n, *_ in rows)
            assert light(rows) == a*den and crossing(rows) == x*den
            assert support(rows)[:2] == (h*den, int(f[1])*den)
            validate(rows, den, p, f, True)
            zero = "Zero" if top else "Top"
            labels = [" ".join(map(str, state)) for state in (*states, sixth)]
            dest.writerow([*f, *p, x, 1, f[1], h, a, *labels, den, f"sixth{zero}{k}",
                           f"sixthTop{k}", int(extends), cuts.get((f, p), "")])
            total[f] += 1
        branch_rows.writerow([*f, *p, prior, 0 if top >= 0 else "", top if top >= 0 else "",
                              top+1, prior-top, cuts.get((f, p), ""), old_failures[k],
                              f"sixthTop{k}" if top >= 0 else ""])
    with (HERE / "fifth177.csv").open() as source:
        reference = {(r["H_positive"]+r["Z_positive"],
                      (int(r["light_layers"]), int(r["broad_layers"])), int(r["X"]))
                     for r in csv.DictReader(source) if r["attained"] == "1"}
    assert not archive and seen == reference and len(seen) == 1867
    assert (count, len(cuts), sum(old_failures.values())) == (211, 19, 966)
    assert total == {"00": 208, "01": 211, "10": 694, "11": 735}
    assert old_gaps == {(): 1516, (1,): 351}
    summary = (SOURCE / "SixthGrid177.lean").read_text().split("def sixthEnds : List Point := [")[1]
    assert summary.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(ends)
    if write:
        TABLE.write_text(content.getvalue())
        RANGES.write_text(ranges.getvalue())
    assert RANGES.read_text() == ranges.getvalue()
    assert TABLE.read_text() == content.getvalue()
    print("177 sixth deletion, 901 prior assignments extend, 966 fail including 351 score gaps")
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on 107 branches")
    return cuts


def quotes(data, text):
    """Recover the six signed preliminary indicators over every host."""
    reused = [0, 3, 24]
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
    source = (SOURCE/"SixthPlans.lean").read_text()
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 57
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
        for g, weight in enumerate(stamps, 1):
            stamped += weight*(current >= g)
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
        signed = (SOURCE/f"SixthSigned{k//4}.lean").read_text()
        charge = lean(tuple(stamps+[rebate]))
        assert f"def charge{k} : Charge := {charge}" in signed
        row = affine(w, top, lo, hi, credit+bonus, T[0])
        assert f"def quote{k+3} : Quote := ⟨{lean(row)},{charge}⟩" in text
        delta = credit + bonus - sum(v*c for v, c in zip(top, (58, 35, 1, 83)))
        yield row, w, T, delta, stamps


def exclude(cuts):
    text = (SOURCE/"SixthQuotes.lean").read_text()
    blocked = (SOURCE / "SixthBounds177.lean").read_text().split("def blocked : List Point := [")[1]

    def point(f, p, x):
        flags = tuple("true" if bit == "1" else "false" for bit in f)
        return lean((flags, p, x))

    assert blocked.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(
        point(f, p, x) for (f, p), x in cuts.items())
    rates = list(quotes(matrix(), text))
    assert len(rates) == 60
    tree_text = text.split("def rejected : List (Point × List Tree) := [\n")[1].split("]\n\n")[0]
    lines = iter(tree_text.splitlines())
    gaps = []
    used = set()
    leaves = groups = forks = cases = 0

    # Use explicit vectors, independently of Lean's simultaneous interval updates.
    domain = [v[::-1] for v in combinations_with_replacement(range(7), 6)]
    assert len(domain) == 924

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
                    assert weight >= 0 or max(values) < 6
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
                axis = [".one", ".two", ".three", ".four", ".five", ".six"].index(next(tokens))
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
    assert (len(used), groups, forks, leaves, cases, min(gaps)) == (60, 128, 819, 947, 574728, 25772)
    print("Full-domain exclusions at", len(cuts), "thresholds,", len(used), "prices,",
          groups, "first-score bands,", forks, "count splits,", leaves, "step pairs,",
          cases, "score/count cases, minimum scaled gap", min(gaps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exclude(witnesses())
