"""Generate the seven-vertex triangle-cover certificate using only integers.

A branch determines whether an edge is present. Masks here use consecutive
bits for unordered pairs, whereas the Lean checker accumulates both directed
incidences. Only the question tree and leaves are passed to Lean.
"""
import argparse
from itertools import combinations
from pathlib import Path

N = 7
EDGES = list(combinations(range(N), 2))
BIT = {(i, j): 1 << k for k, (u, v) in enumerate(EDGES) for i, j in ((u, v), (v, u))}
ENDS = {BIT[e]: e for e in EDGES}
ALL = (1 << len(EDGES)) - 1


def clique(vertices):
    return sum(BIT[e] for e in combinations(vertices, 2))


TRIPLES = [clique(t) for t in combinations(range(N), 3)]
FOURS = [clique(t) for t in combinations(range(N), 4)]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def witness(yes, no):
    """Search for a directed cover that works for every remaining completion."""
    possible = [t for t in TRIPLES if not t & no]

    def extend(uncovered, red, pred):
        for i, u in pred.items():
            for j, v in pred.items():
                if i >= j or u == j or v == i or u == v:
                    continue
                if not (BIT[i, j] & no or (BIT[i, v] | BIT[j, u]) & yes):
                    return None
        if not uncovered:
            return pred
        for edge in bits(uncovered[0]):
            marked = red | edge
            if any(t & marked == t for t in possible):
                continue
            i, j = ENDS[edge]
            for head, tail in ((i, j), (j, i)):
                if head in pred:
                    continue
                result = extend([t for t in uncovered if not t & edge],
                                marked, {**pred, head: tail})
                if result is not None:
                    return result
        return None

    return extend(possible, 0, {})


def solve(yes, no):
    for t in FOURS:
        if t & yes == t:
            vertices = sorted({x for edge in bits(t) for x in ENDS[edge]})
            return "(.four " + " ".join(map(str, vertices)) + ")"
    # Prefer queries closing the most triangles. This heuristic affects
    # tree size only. Both answers are always checked at each internal node.
    rank = {edge: 0 for edge in bits(ALL ^ yes ^ no)}
    for t in TRIPLES:
        if not t & no:
            for edge in bits(t & ~yes):
                rank[edge] += [1, 3, 10][(t & yes).bit_count()]
    edge = max(rank, key=rank.get, default=0)
    if not edge or (len(rank) < 10 and rank[edge] < 18):
        pred = witness(yes, no)
        if pred is not None:
            code = sum(pred.get(i, i) << (3*i) for i in range(N))
            return f"(.leaf {code})"
    if not edge:
        raise ValueError(f"uncovered graph {yes}")
    i, j = ENDS[edge]
    return f"(.fork {i} {j}\n  " + solve(yes | edge, no) + "\n  " + solve(yes, no | edge) + ")"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    tree = solve(clique((0, 1, 2)), 0)
    text = """import Order67G11CoreSizeCheck

namespace Erdos151.Order67.G11Core.Orient
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seven : Tree 7 :=
  """ + tree + """

theorem seven_checked : check (initial 7) 0 seven = true := by decide +kernel

#print axioms seven_checked
end Erdos151.Order67.G11Core.Orient
"""
    path = Path(__file__).with_name("Order67G11CoreSizeData.lean")
    if args.write:
        path.write_text(text, encoding="utf-8", newline="\n")
    if path.read_text(encoding="utf-8-sig") != text:
        raise ValueError(f"Certificate mismatch in {path}")
    print(f"{tree.count('.fork')} splits, {tree.count('.leaf')} orientations, "
          f"{tree.count('.four')} four-cliques")


if __name__ == "__main__":
    main()
