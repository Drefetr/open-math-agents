"""Render the deletion proof from Order67G11Tide.json.

Run with --write to recreate the Lean inputs. The default checks that
the stored proof trees match them. Order67G11TideCheck.py independently
replays the numerical comparisons in the same certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREFIX = "Order67G11Tide"
MAX_BATCH = 175


def literal(values):
    return "⟨" + ",".join(map(str, values)) + "⟩"


def plan(p):
    if not p:
        return ".empty"
    if p[0] == 0:
        _, choice, moves = p
        return "(.choose " + literal(choice) + " [" + ",".join(map(literal, moves)) + "])"
    j, k, left, right = p
    return f"(.{['pop', 'excess'][j-1]} {k}\n {plan(left)}\n {plan(right)})"


def guide(p):
    if not p:
        return ".empty"
    if len(p) == 1:
        return "(.pay " + plan(p[0]) + ")"
    j, k, left, right = p
    return f"(.cut {j} {k}\n {guide(left)}\n {guide(right)})"


def size(p):
    if not p:
        return 1
    if len(p) == 1:
        return 1 + size(p[0])
    if len(p) == 3:
        return 1 + len(p[2])
    return 1 + size(p[2]) + size(p[3])


def header(dep, desc):
    return f"""import {PREFIX}{dep}

/-! {desc}
Regenerate with python Order67G11TideRender.py --write. -/
namespace Erdos151.Order67.G11Core.Tide
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def footer(name):
    return f"""
#print axioms {name}
end Erdos151.Order67.G11Core.Tide
"""


def fork(xs):
    # Bank.get consumes the least significant bit first.
    if len(xs) == 1:
        return "(.leaf " + xs[0] + ")"
    return f"(.fork\n {fork(xs[::2])}\n {fork(xs[1::2])})"


def layer(level, rows, last):
    dep = "Guide" if last else "Level" + str(level+1)
    prev = "Bank.sound_nil" if last else f"Level{level+1}.valid"
    text = [header(dep, f"Payment proofs after {level} deletions."),
            f"\nnamespace Level{level}\n"]

    def build(label, items):
        if len(items) > 1 and sum(size(g) for _, g in items) > MAX_BATCH:
            build(label+"l", items[::2])
            build(label+"r", items[1::2])
            text.append(f"""
def cells{label} : Bank := .fork cells{label}l cells{label}r
theorem valid{label} : cells{label}.Sound :=
  Bank.sound_fork valid{label}l valid{label}r
""")
            return
        data = fork([literal(cell) for cell, _ in items])
        proof = fork([plan(g) for _, g in items])
        text.append(f"""
def cells{label} : Bank :=
  {data}

private def trace{label} : Batch :=
  {proof}

theorem valid{label} : cells{label}.Sound :=
  Batch.sound (d := trace{label}) {prev} (by decide +kernel)
""")
    build("", rows)
    text.append(f"\nend Level{level}\n")
    text.append(footer(f"Level{level}.valid"))
    return "".join(text)


def narrow(box):
    t, top, e, excess, d, debt, u, upper = box
    t = max(t, (d+4)//5, u, 21)
    e = max(10 if upper <= 4 else 8, e, u, 2*t-10*upper, (14*t+47)//48)
    excess = max(0, min(excess, 99-t, 5*upper, debt))
    top = max(0, min(top, 99-e, 43, (excess+10*upper)//2, 48*excess//14))
    u = max(u, (e+4)//5, (2*t+9-excess)//10)
    return [t, top, e, excess, max(d,e), min(debt,5*top), u, min(upper,top,excess)]


def coverage(tree):
    text = [header("Level1", "All initial states with energy at most 99.")]

    def build(label, box, p):
        if label:
            text.append(f"\nprivate def start{label} : Start := {literal(box)}\n")
        lhs = ("private theorem proof" + label + " : start" + label + ".Covers"
               if label else "theorem all_covered : firstStart.Covers")
        if len(p) == 4 and size(p) > MAX_BATCH:
            j, k, lo, hi = p
            left, right = narrow(box), narrow(box)
            left[2*j+1], right[2*j] = k, k+1
            build(label+"l", left, lo)
            build(label+"r", right, hi)
            text.append(f"""
{lhs} :=
  Guide.join {j} {k} proof{label}l proof{label}r (by decide +kernel)
""")
        else:
            text.append(f"""
private def trial{label} : Guide :=
  {guide(p)}

{lhs} :=
  Guide.covers (g := trial{label}) Level1.valid (by decide +kernel)
""")
    build("", [21,43,8,78,8,215,3,43], tree)
    text.append(footer("all_covered"))
    return "".join(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = (ROOT / (PREFIX + ".json")).read_bytes()
    print("Tide certificate SHA256", hashlib.sha256(raw).hexdigest())
    proof = json.loads(raw)
    levels = proof["banks"]
    files = [(f"Level{i}", layer(i, levels[i-1], i == len(levels)))
             for i in range(len(levels), 0, -1)]
    files.append(("Cover", coverage(proof["start"])))
    for base, source in files:
        path = ROOT / (PREFIX + base + ".lean")
        if args.write:
            path.write_text(source, encoding="utf-8", newline="\n")
        if path.read_text(encoding="utf-8-sig") != source:
            raise ValueError("Regeneration mismatch for " + path.name)
        print(f"{path.name} matches, {source.count('decide +kernel')} kernel checks")


if __name__ == "__main__":
    main()
