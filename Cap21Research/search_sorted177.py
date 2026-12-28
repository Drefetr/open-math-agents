"""Replay all 28 sorted fees at each retained branch/X pair at order 177.

Validate the first rejected X with affine prices on the unrestricted host
domain. All larger X on that branch use the same proof by monotonicity.
"""
from collections import Counter
import csv
import io
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re

import numpy as np

from immediate177 import fees
from search_maximum177 import (GRID, PairedDomain, affine, domain, extend, lean, matrix,
                               minimum, pack, plans, price, trajectory)
from search_sixth177 import endpoints as previous, extensions, grade, mix, state_text
from search_z177 import SOURCE, archived, crossing, light, render, support, validate

HERE = Path(__file__).parent
CUTS = HERE / "sorted_cuts177.json"
TABLE = HERE / "sorted177.csv"
RANGES = HERE / "sorted_ranges177.csv"


def residual(rows, den, prefix):
    pool = Counter()
    for n, role, state, _ in rows:
        if role == "pre":
            pool[tuple(state[:6])] += n
    for state in prefix:
        pool[state] -= den
    assert sum(pool.values()) == 29*den and min(pool.values()) >= 0
    return 26+max(grade(state) for state, n in pool.items() if n)


def block_text(block):
    text = """import SortedProfile177

namespace Erdos151.Cap21.Limit.Sorted
open LiveCell Role Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

"""
    for k, (z, v, w, t, r, y, pair) in block:
        for side, (code, (i, j), h, size, x, den, rows) in zip(("Top", "Zero"), pair):
            key = f"Sorted{side}{k}_177"
            prefix = render(k, (code, h, [(i, j)], den, rows)).split("def block")[0]
            text += prefix.replace(f"H{k:02d}_177", key)
            flags = ",".join("true" if bit == "1" else "false" for bit in code)
            root = f"⟨{z[0]},{z[1]},{z[2]},{z[3]},true⟩"
            next_height = residual(rows, den, (z, v, w, t, r, y))
            text += f"""theorem sorted{side}{k} : Fixed ⟨{i},{j}⟩ ⟨{flags}⟩ {h} {size-h} {x} {code[1]}
    {root} {state_text(v)} {state_text(w)} {state_text(t)} {state_text(r)} {state_text(y)} {next_height} := by
  apply certify (D:={den}) (L:={key}Hosts) (U:={key}Entries)
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms sorted{side}{k}

"""
    return text+"end Erdos151.Cap21.Limit.Sorted\n"


def endpoints():
    """Recover the exact selected states and the four integer counts."""
    for file in sorted(SOURCE.glob("SortedBlock*_177.lean")):
        text = file.read_text()
        block = []
        for label in re.finditer(r"theorem sortedTop(\d+) : Fixed ⟨(\d+),(\d+)⟩ ⟨(true|false),(true|false)⟩"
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
                tag = f"Sorted{name}{k}_177"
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
                   "fourth_state", "fifth_state", "sixth_state", "next_height", "denominator", "zero_proof", "top_proof",
                   "previous_assignment_extends", "first_excluded_X"])
    ranges = io.StringIO()
    branch_rows = csv.writer(ranges, lineterminator="\n")
    branch_rows.writerow(["H_positive", "Z_positive", "light_layers", "broad_layers",
                          "prior_max_X", "min_X", "max_X", "attained_count", "excluded_count",
                          "first_excluded_X", "previous_assignment_failures", "top_proof"])
    total = Counter()
    seen = set()
    old_failures = Counter()
    maxima = Counter()
    cuts = {}
    ends = []
    count = 0
    archive = dict(endpoints())
    assert len(archive) == 48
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
            old_fees = list(fees(old, d, prefix))
            assert old_fees[1][:2] == (1, 0) and old_fees[1][2] > old_fees[1][3]
            extends = all(l <= r for _, _, l, r in old_fees)
            old_failures[k] += not extends
            assert (f, p, x) not in seen
            seen.add((f, p, x))
            if x > top:
                dest.writerow([*f, *p, x, 0] + [""]*13 + [0, top+1])
                continue
            den, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            assert sixth in extensions(rows, den, states)
            history = [*states, sixth]
            g = residual(rows, den, history)
            tests = list(fees(rows, den, history))
            assert [(j, ell) for j, ell, _, _ in tests] == [
                (j, ell) for j in range(7) for ell in range(j+1)]
            assert all(l <= r for _, _, l, r in tests)
            assert all(n > 0 for n, *_ in rows)
            assert light(rows) == a*den and crossing(rows) == x*den
            assert support(rows)[:2] == (h*den, int(f[1])*den)
            validate(rows, den, p, f, True)
            zero = "Zero" if top else "Top"
            labels = [" ".join(map(str, state)) for state in (*states, sixth)]
            dest.writerow([*f, *p, x, 1, f[1], h, a, *labels, g, den, f"sorted{zero}{k}",
                           f"sortedTop{k}", int(extends), cuts.get((f, p), "")])
            total[f] += 1
        maxima[top] += 1
        branch_rows.writerow([*f, *p, prior, 0 if top >= 0 else "", top if top >= 0 else "",
                              top+1, prior-top, cuts.get((f, p), ""), old_failures[k],
                              f"sortedTop{k}" if top >= 0 else ""])
    with (HERE / "sixth177.csv").open() as source:
        reference = {(r["H_positive"]+r["Z_positive"],
                      (int(r["light_layers"]), int(r["broad_layers"])), int(r["X"]))
                     for r in csv.DictReader(source) if r["attained"] == "1"}
    assert not archive and seen == reference and len(seen) == 1848
    assert (count, len(cuts), sum(old_failures.values())) == (91, 107, 1848)
    assert total == {"00": 101, "01": 42, "10": 246, "11": 55}
    assert (max(maxima), maxima[20], maxima[-1], maxima[0]) == (20, 1, 59, 5)
    summary = (SOURCE / "SortedGrid177.lean").read_text().split("def sortedEnds : List Point := [")[1]
    assert summary.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(ends)
    if write:
        TABLE.write_text(content.getvalue())
        RANGES.write_text(ranges.getvalue())
    assert RANGES.read_text() == ranges.getvalue()
    assert TABLE.read_text() == content.getvalue()
    print("177 sorted immediate losses, 1848 old assignments fail the first zero-subset fee")
    print("Checked", count, "endpoints,", sum(total.values()), "attainable pairs on 48 branches,",
          28*sum(total.values()), "fee tests, maximum X = 20")
    return cuts


def adjusted(w, extra):
    """Move each nonzero layer price into a slot with a variable threshold."""
    clean = w.copy()

    def family(first, last, step, cap):
        items = [((i-first)//step, w[i]) for i in range(first, last+1, step) if w[i]]
        assert len(items) <= cap
        for i in range(first, last+1, step):
            clean[i] = 0
        return (items+[(0, 0)]*cap)[:cap]

    (m, clean[25]), (n, clean[27]) = family(1, 43, 2, 2)
    (a, clean[70]), (b, clean[72]) = family(46, 88, 2, 2)
    (c, clean[124]), (d, clean[125]) = family(112, 133, 1, 2)
    (t, clean[311]), = family(299, 319, 1, 1)
    (i, clean[327]), = family(320, 336, 1, 1)
    t += 1
    clean[149] += extra+w[0]+(t-13)*clean[311]+(i-7)*clean[327]
    return clean, (w[0], m, n, a, b, c, d, t, i, extra)


def costs(w, grid, paid, t, i):
    """Reconstruct the 43 line bounds and 560 (q, r, b) bounds per plan."""
    rate = w[136]

    line = [int(x)*w[148]-paid*i for i, x in enumerate(grid.deficiency[35])]
    best = [max(line[i]+line[t-i] for i in range(max(0, t-21), min(t, 21)+1)) for t in range(43)]

    def reward(q, g, v, j, e):
        sel = not v and g <= 8
        outer = not v and (g <= 8 or g > q-4)
        bound = g+j-8*v-e
        light = not v and q == 8
        light_ext = not v and (q == 8 or g > q-4)
        return (w[289]*v+w[297]*(2*v+e)-w[290]*j-2*w[149]*max(0, 7-g)
                + w[293]*(v+j*(e==2))
                + 2*w[298]*(9*g-66 if light else bound)
                + 2*w[311]*(5*(g-8) if light else t*bound)
                + 2*w[327]*(min((i+5)*(q-8)-5*(q-g), (i+5)*g) if not v else (i+5)*bound)
                + 2*w[140]*(9*g-66 if sel else bound)+2*w[0]*(0 if light else bound)+2*w[45]*(q-8 if sel else bound)
                + 2*(w[25]+w[27])*(g-8 if light else 0)
                + 2*(w[70]+w[72])*(g-8 if sel else 0)
                + 2*(w[124]+w[125])*(g-8 if sel else bound)
                + 2*w[134]*(min(g, q-8) if sel else bound)
                + w[357]*(2*q-g-8 if light_ext else bound)
                + w[381]*(2*q-g-8 if outer else bound)
                + w[404]*(sel-light)+rate*sel)

    def scores(q, r, b):
        for g in range(q+1):
            val = best[r+2*b+g]
            yield val+reward(q, g, 0, 0, 0)
            for j in range(2):
                for e in range(3):
                    if 8+e <= g+j <= q and 3*e+2*b <= 6:
                        yield val+reward(q, g, 1, j, e)

    values = []
    for q in range(8, 22):
        for r in range(22-q):
            for b in range(22-q-r):
                assert len(values) == 560-(22-q)*(23-q)*(24-q)//6+r*(45-2*q-r)//2+b
                values.append(max(scores(q, r, b)))
    return pack(best), pack(values)


def block(k, item, grid):
    _, tags, (lo, hi, _, raw, top, c, sec, charge) = item
    weights = dict(raw)
    w = [weights.get(i, 0) for i in range(407)]
    clean, params = adjusted(w, charge)
    plan = price(clean, top, lo, hi, c, grid)
    capped = clean.copy()
    capped[149] = w[149]
    a, b = costs(capped, grid, plan[0][4], *params[7:9])
    u, v = trajectory(w)
    return f"""def plan{k} : Plan := {lean(plan)}
def terms{k} : Terms := {lean(params)}
def stamp{k} : Charge := {lean(tuple(tags+[sec]))}
def caps{k} : Caps := ⟨plan{k},
  {a},
  {b}⟩

def fast{k} : Fast := ⟨caps{k},
  {u},
  {v}⟩

"""


def quotes(data):
    """Recalculate all columns, including the signed score thresholds and the slack rebate."""
    text = (SOURCE / "SortedQuotes.lean").read_text()
    for index, (row, *_) in enumerate(plans(data)):
        if index in (0, 1, 8):
            k = (0, 1, 8).index(index)
            assert f"def quote{k} : Quote := ⟨r{index},Sorted.zero,false⟩" in text
            yield row, [0]*12, 10
        if index == 8:
            break
    grid = PairedDomain(21, 177)
    initial, first = domain(data)
    A, targets, eq, n, roles, states, tags = extend(data, True, "11")[0]
    assert n == 140 and len(roles) == 247379
    A[406] = tags[:, 0]
    m, b, _, q, e, B, left, right = states.T
    loss, live, link, extra = tags.T
    current = 3*e+2*B-26
    g = left+right-m+q-2*(b-loss)
    gone = (roles == 1) | (roles == 2)
    light = (roles == 0) & (live == 0) & (q == 8)
    slack = A[0] - 2*((~light)*(roles == 0)*(g+link-8*live-extra) + gone*np.maximum(0, e-11))
    cuts = json.loads(CUTS.read_text())
    assert len(cuts) == 483
    base = targets[0]
    delta_i = targets[GRID.index((1, 1))]-targets[GRID.index((0, 1))]
    delta_j = targets[GRID.index((0, 1))]-base
    # The free rate already prices H+A exactly. Remove the minimum
    # H+A >= broad from the target slopes before extracting the quote.
    assert (delta_i[136], delta_j[136], base[136]) == (0, 1, 0)
    delta_j[136] = 0
    assert A.dtype.kind == "i" and A.min() >= -32768 and A.max() <= 32767
    A = A.astype(np.int16)
    for k, (lo, hi, stamps, raw, sec, reserve) in enumerate(cuts):
        assert -20 <= lo <= hi <= 13 and 0 <= sec <= 10 and reserve >= 0
        assert len(stamps) == 12 and all(type(a) is int for a in stamps)
        assert sorted(set(i for i, _ in raw)) == [i for i, _ in raw]
        assert all(type(i) is int and 0 <= i <= 406 and type(v) is int and v and
                   (v > 0 or eq[i] or i in (136, 404)) for i, v in raw)
        weights = dict(raw)
        w = [weights.get(i, 0) for i in range(407)]
        assert w[406] >= 0 and w[296] == 0
        ix = np.flatnonzero(w)
        # charge = max(0, ceil((initial-sec)/3)-1), for j=1, ell=0
        fee = slack-2*gone*np.maximum(0, (initial-sec-1)//3)
        limit = 32768*sum(map(abs, w))+sum(map(abs, stamps))+reserve*int(abs(fee).max())
        assert limit < 2**63
        val = np.array(w, dtype=np.int64)[ix] @ A[ix] + reserve*fee
        for gate, stamp in enumerate(stamps, -1):
            if stamp:
                val += stamp*((current >= gate) & (roles == 1))
        top = [int(val[(roles == i) & (initial <= hi)].max()) for i in range(3)]
        top.append(int(val[roles == 3].max()))
        credit = top[1]-int(val[first & (initial >= lo) & (initial <= hi)].max())
        assert credit >= 0
        row = list(affine(w, top, lo, hi, credit, base))
        row[3] -= 2*reserve*max(0, (hi-sec-1)//3)
        row[4:6] = [sum(a*int(b) for a, b in zip(w, delta)) for delta in (delta_i, delta_j)]
        item = row, stamps, (lo, hi, stamps, raw, top, credit, sec, reserve)
        group = k//3 if k < 36 else 12+(k-36)//2
        source = (SOURCE / f"SortedRate{group:03d}.lean").read_text()
        assert block(k, item, grid) in source, k
        signed = lean(tuple(stamps+[sec]))
        charged = "true" if reserve else "false"
        assert f"def quote{k+3} : Quote := ⟨{lean(tuple(row))},{signed},{charged}⟩" in text
        yield row, stamps, sec


def exclude(cuts):
    def point(f, p, x):
        return lean((tuple("true" if bit == "1" else "false" for bit in f), p, x))

    bounds = (SOURCE / "SortedBounds177.lean").read_text().split("def blocked : List Point := [")[1]
    assert bounds.split("]")[0].replace(" ", "").replace("\n", "") == ",".join(
        point(f, p, x) for (f, p), x in cuts.items())
    rates = list(quotes(matrix()))
    assert len(rates) == 486
    catalog = (SOURCE / "SortedQuotes.lean").read_text().split("def catalog : List Quote := [")[1]
    assert re.findall(r"quote(\d+)", catalog.split("]")[0]) == list(map(str, range(len(rates))))
    schedules = "".join(file.read_text() for file in sorted(SOURCE.glob("SortedSchedule*.lean")))
    blocks = re.findall(r"def case(\d+) : Point := (\S+)\ndef refs\1 : List ℕ := \[([^]]+)\]"
                        r"\ndef trees\1 : List Tree := \[([^]]+)\]", schedules)
    assert len(blocks) == len(cuts) == 107
    axes = "neg zero one two three four five six seven eight nine ten".split()
    # Partition explicit vectors instead of propagating monotone bounds at each fork.
    vectors = np.array([v[::-1] for v in combinations_with_replacement(range(7), len(axes))],
                       dtype=np.int8)
    assert vectors.shape == (18564, 12)
    gaps = []
    used = set()
    leaves = groups = forks = cases = 0
    for (_, pt, refs, source), ((f, p), x) in zip(blocks, cuts.items()):
        assert pt == point(f, p, x)
        ids = list(map(int, refs.split(",")))
        assert max(ids) < len(rates)
        tokens = iter(re.findall(r"[a-z]+|\d+", source))

        def step(low, high, cap):
            nonlocal leaves
            left, right, cut = [int(next(tokens)) for _ in range(3)]
            for index, upper in ((left, False), (right, True)):
                used.add(ids[index])
                row, stamps, sec = rates[ids[index]]
                lo, hi, flag, base, i, j, h, rate, bare = row
                assert lo <= (-20 if band == 6 else band) and band <= hi
                assert flag == "false" or f[1] == "1"
                assert h >= 0 or f[0] == "0" or cap < 0
                assert bare >= 0 and (not upper or rate >= 0)
                assert sec == 10 or high[sec+2] <= 1
                assert all(s >= 0 or u < 6 for s, u in zip(stamps, high))
                edge = max(minimum(f, p), cap) if h >= 0 else max(-cap, 0)
                size = cut+1 if upper else (cut if rate < 0 else 0)
                gap = base+i*p[0]+j*p[1]+h*edge+rate*size+bare*x
                gap += sum(s*(a if s >= 0 else b) for s, a, b in zip(stamps, low, high))
                assert gap > 0, (f, p, x, band, ids[index], gap)
                gaps.append(gap)
            leaves += 1

        def tree(counts):
            nonlocal cases, forks
            kind = next(tokens)
            assert len(counts)
            if kind == "fork":
                axis, threshold = axes.index(next(tokens)), int(next(tokens))
                below = counts[:, axis] <= threshold
                forks += 1
                tree(counts[below])
                tree(counts[~below])
                return
            cases += len(counts)
            low, high = counts.min(axis=0).tolist(), counts.max(axis=0).tolist()
            if kind == "leaf":
                step(low, high, 0)
            else:
                assert kind == "fringe"
                threshold = int(next(tokens))
                assert threshold > 0
                step(low, high, -threshold)
                step(low, high, threshold+1)

        for band in range(6, 14 if f[1] == "1" else 12):
            tree(vectors)
            groups += 1
        assert next(tokens, None) is None
    assert cases == groups*len(vectors) and (groups, forks, min(gaps)) == (752, 10953, 18900)
    assert leaves == 11734 and len(used) == 484
    print("Sorted prices, 483 new, 3 reused, 247379 columns,", groups, "first-score bands,",
          forks, "count splits,", leaves, "step pairs,", cases, "score/count cases, minimum scaled gap",
          min(gaps))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exclude(witnesses())
