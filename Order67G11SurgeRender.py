"""Render the deletion proof from Order67G11Surge.json.

Run with --write to recreate the Lean inputs. The default checks that
the stored proof trees match them. Order67G11SurgeCheck.py independently
replays the numerical comparisons in the same certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREFIX = "Order67G11Surge"
MAX_BATCH = 175


from Order67G11TideRender import literal, plan, guide, size, fork, narrow


def header(dep, desc):
    return f"""import {PREFIX}{dep}

/-! {desc}
Regenerate with python Order67G11SurgeRender.py --write. -/
namespace Erdos151.Order67.G11Core.Surge
open Tide
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def footer(name):
    return f"""
#print axioms {name}
end Erdos151.Order67.G11Core.Surge
"""


def layer(level, rows, last):
    dep = "Start" if last else "Level" + str(level+1)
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


def coverage(tree):
    text = [header("Level1", "The middle band of initial excess, 16 through 51.")]

    def build(label, box, p):
        if label:
            text.append(f"\nprivate def start{label} : Start := {literal(box)}\n")
        lhs = ("private theorem proof" + label + " : Covers start" + label
               if label else "theorem all_covered : Covers first")
        if len(p) == 4 and size(p) > MAX_BATCH:
            j, k, lo, hi = p
            left, right = narrow(box), narrow(box)
            left[2*j+1], right[2*j] = k, k+1
            build(label+"l", left, lo)
            build(label+"r", right, hi)
            text.append(f"""
{lhs} :=
  Surge.join {j} {k} proof{label}l proof{label}r (by decide +kernel)
""")
        else:
            text.append(f"""
private def trial{label} : Guide :=
  {guide(p)}

{lhs} :=
  Surge.covers (g := trial{label}) Level1.valid (by decide +kernel)
""")
    build("", [21,42,16,51,16,210,3,42], tree)
    text.append(footer("all_covered"))
    return "".join(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = (ROOT / (PREFIX + ".json")).read_bytes()
    print("Surge certificate SHA256", hashlib.sha256(raw).hexdigest())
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
