"""Replay the full order-177 projection after the fifth deletion.

Read the ordered endpoint proofs, mix exact integer numerators and test
every prior pair. Enumerate simple bare graphs on the selected vertices
independently of the residual-capacity formulas used by Lean.
"""
from collections import Counter
import csv
from functools import lru_cache
import io
from itertools import combinations
from pathlib import Path
import re

from search_fourth177 import endpoints as previous, grade, mix
from search_z177 import (render, SOURCE, archived, crossing, mass,
                         light, support, validate)

HERE = Path(__file__).parent
TABLE = HERE / "fifth177.csv"
RANGES = HERE / "fifth_ranges177.csv"


def block_text(block):
    text = """import FifthProfile177

namespace Erdos151.Cap21.Limit.StepFive
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, (z, v, w, t, r, pair) in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Fifth{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            root = f"⟨{z[0]},{z[1]},{z[2]},{z[3]},true⟩"
            text += f"""theorem fifth{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    {root} {state_text(v)} {state_text(w)} {state_text(t)} {state_text(r)} := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms fifth{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.StepFive\n"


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
    for file in sorted(SOURCE.glob("FifthBlock*_177.lean")):
        text = file.read_text()
        block = []
        for label in re.finditer(r"theorem fifthTop(\d+) : Fixed ⟨(\d+),(\d+)⟩ ⟨(true|false),(true|false)⟩"
                                 r" (\d+) (\d+) (\d+) ([01])\n    (.*) := by", text):
            k, i, j, h, a, top, high = map(int, label.group(1, 2, 3, 6, 7, 8, 9))
            code = "".join("1" if flag == "true" else "0" for flag in label.group(4, 5))
            assert int(code[1]) == high
            m, b, active, q = map(int, re.match(r"⟨(\d+),(\d+),(\d+),(\d+),true⟩", label[10]).groups())
            root = m, b, active, q, q-8, b
            v, w, t, r = [tuple(map(int, state)) for state in re.findall(
                r"⟨⟨(\d+),(\d+),(\d+),(\d+),true⟩,(\d+),(\d+)⟩", label[10])]
            pair = []
            for name, x in [("Top", top), ("Zero", 0)][:1+int(top > 0)]:
                tag = f"Fifth{name}{k}_177"
                den = int(re.search(rf"\(D:=(\d+)\) \(L:={tag}Hosts\)", text).group(1))
                rows = archived(file.stem, tag)
                assert den > 0 and crossing(rows) == den*x
                pair.append((code, (i, j), h, h+a, x, den, rows))
            block.append((k, (root, v, w, t, r, pair)))
            yield block[-1]
        assert block and block_text(block) == text


def diagnostic(k, prefix, prev, failures):
    """Match the exact old denominators, labels and crossing indices in Lean."""
    code, (i, j), _, _, top = prev[0][:5]
    flags = ",".join("true" if bit == "1" else "false" for bit in code)
    z, v, w, t = prefix
    root = f"⟨{z[0]},{z[1]},{z[2]},{z[3]},true⟩"
    return f"""  ⟨⟨⟨{flags}⟩,⟨{i},{j}⟩,{top}⟩,{prev[-1][-2]},{prev[0][-2]},
    FourthZero{k}_177Hosts,FourthTop{k}_177Hosts,
    {root},{state_text(v)},{state_text(w)},{state_text(t)},
    [{",".join(map(str, failures))}]⟩"""


def whole_units(rows, den):
    """Partition all states of shifted score at least one into three groups."""
    buckets = Counter()
    for n, role, state, _ in rows:
        if role == "pre" and grade(state) >= 1:
            a = state[2]
            buckets[a if grade(state) == 1 and a in (4, 5) else 0] += n
    assert sum(buckets.values()) >= 5*den
    return sum(v//den for v in buckets.values())


def witnesses(write=False):
    content = io.StringIO()
    dest = csv.writer(content, lineterminator="\n")
    dest.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers", "X", "attained",
                   "min_Z", "witness_H", "witness_A", "first_state", "second_state", "third_state",
                   "fourth_state", "fifth_state", "denominator", "zero_proof", "top_proof",
                   "previous_assignment_extends"])
    ranges = io.StringIO()
    branch_rows = csv.writer(ranges, lineterminator="\n")
    branch_rows.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                          "prior_max_X", "min_X", "max_X", "attained_count", "excluded_count",
                          "previous_assignment_failures", "top_proof"])
    total = Counter()
    seen = set()
    old_failures = Counter()
    segments = []
    count = 0
    archive = dict(endpoints())
    assert len(archive) == 109
    for k, (*prefix, prev) in sorted(previous()):
        f, p, h, size, top = prev[0][:5]
        *states, fifth, pair = archive.pop(k)
        assert states == prefix
        assert all(q[4:] == (q[3]-8, q[1]) for q in (*states, fifth))
        assert fifth in ((9, 12, 3, 9, 1, 12), (9, 12, 4, 9, 1, 12))
        failures = []
        assert pair[0][:5] == prev[0][:5]
        a = size-h
        count += len(pair)
        for x in range(top+1):
            d, old = mix(prev[-1][-2:], prev[0][-2:], top, x)
            extends = bool(extensions(old, d, prefix))
            assert (whole_units(old, d) >= 5) == extends
            if not extends:
                failures.append(x)
                old_failures[k] += 1
            # No integer score threshold cuts between four and five units.
            assert not any(4*d < sum(n for n, role, state, _ in old
                                     if role == "pre" and grade(state) >= g) < 5*d
                           for g in range(-20, 14))
            assert (f, p, x) not in seen
            seen.add((f, p, x))
            den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            assert fifth in extensions(rows, den, prefix)
            assert whole_units(rows, den) >= 5
            assert all(n > 0 for n, *_ in rows)
            assert light(rows) == a*den and crossing(rows) == x*den
            assert support(rows)[:2] == (h*den, int(f[1])*den)
            validate(rows, den, p, f, True)
            zero = "Zero" if top else "Top"
            labels = [" ".join(map(str, state)) for state in (*prefix, fifth)]
            dest.writerow([*f, *p, x, 1, f[1], h, a, *labels, den, f"fifth{zero}{k}",
                           f"fifthTop{k}", int(extends)])
            total[f] += 1
        if failures:
            segments.append(diagnostic(k, prefix, prev, failures))
        branch_rows.writerow([*f, *p, top, 0, top, top+1, 0, old_failures[k], f"fifthTop{k}"])
    diag = (SOURCE / "FifthDiagnostics177.lean").read_text()
    assert diag.split("def segments : List Segment := [\n")[1].split("]\n\n")[0] == ",\n".join(segments)
    with (HERE / "fourth177.csv").open() as source:
        reference = {(r["H_positive"]+r["Z_positive"],
                      (int(r["light_layers"]), int(r["broad_layers"])), int(r["X"]))
                     for r in csv.DictReader(source) if r["attained"] == "1"}
    assert not archive and seen == reference and len(seen) == 1867
    assert (count, len(old_failures), sum(old_failures.values())) == (214, 16, 83)
    assert total == {"00": 209, "01": 213, "10": 705, "11": 740}
    if write:
        TABLE.write_text(content.getvalue())
        RANGES.write_text(ranges.getvalue())
    assert RANGES.read_text() == ranges.getvalue()
    assert TABLE.read_text() == content.getvalue()
    print("177 fifth deletion, 83 prior assignments on 16 branches require reweighting")
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on 109 branches")


if __name__ == "__main__":
    witnesses()
