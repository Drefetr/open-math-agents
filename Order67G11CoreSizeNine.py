"""Regenerate the nine-vertex orientation certificate, including relabellings."""
from pathlib import Path
import argparse
from itertools import combinations

N = 9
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

    remaining = None if yes | no == ALL else 900

    def extend(uncovered, red, pred):
        nonlocal remaining
        if remaining is not None:
            remaining -= 1
            if remaining < 0:
                return None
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



ORDER = [BIT[i, j] for j in range(N) for i in range(j)]


def improve(yes, no):
    """Find a permutation strictly improving the current adjacency prefix."""
    def search(prefix, remaining):
        index = len(prefix)
        if not remaining:
            return None
        for i in sorted(remaining):
            for j, k in enumerate(prefix):
                known = BIT[i, k] & yes
                if no & BIT[index, j] and known:
                    return prefix + [i] + sorted(remaining - {i})
                if not no & BIT[index, j] and not known:
                    break
            else:
                improved = search(prefix + [i], remaining - {i})
                if improved:
                    return improved
        return None

    return search([], set(range(N)))


def encode(seq):
    return sum(value << (4*i) for i, value in enumerate(seq))


def solve(yes, no, size):
    for t in FOURS:
        if t & yes == t:
            vertices = sorted({x for edge in bits(t) for x in ENDS[edge]})
            return "(.done (.four " + " ".join(map(str, vertices)) + "))"
    p = improve(yes, no)
    if p:
        q = [p.index(i) for i in range(N)]
        return f"(.reject {encode(p)} {encode(q)})"
    if size >= len(ORDER) - 8:
        pred = witness(yes, no)
        if pred is not None:
            code = encode([pred.get(i, i) for i in range(N)])
            return f"(.done (.leaf {code}))"
    if size == len(ORDER):
        assert all(sum(bool(yes & BIT[i, j]) for j in range(N) if j != i) >= 6
                   for i in range(N))
        return ".dense"
    edge = ORDER[size]
    i, j = ENDS[edge]
    return i, j, solve(yes | edge, no, size + 1), solve(yes, no | edge, size + 1)


def render(tree):
    blocks = []
    stats = {"fork": 0, "reject": 0, "leaf": 0, "four": 0, "dense": 0}

    def count(t):
        if isinstance(t, str):
            for key in stats:
                if key in t:
                    stats[key] += 1
            return 0
        stats["fork"] += 1
        return 1 + count(t[2]) + count(t[3])

    def literal(t):
        if isinstance(t, str):
            return t
        i, j, left, right = t
        return f"(.fork {i} {j}\n  " + literal(left) + "\n  " + literal(right) + ")"

    def emit(t, yes, no):
        value = literal(t)
        if value.count(".fork") > 600:
            i, j, left, right = t
            edge = (1 << (N*i + j)) | (1 << (N*j + i))
            a = emit(left, yes | edge, no)
            b = emit(right, yes, no | edge)
            value = f".fork {i} {j} tree{a} tree{b}"
            proof = (f"compose (yes := {yes}) (no := {no}) (i := {i}) (j := {j}) "
                     f"ok{a} ok{b}")
        else:
            proof = "by decide +kernel"
        index = len(blocks)
        blocks.append(f"def tree{index} : Plan :=\n  {value}\n\n"
                      f"theorem ok{index} : valid {yes} {no} tree{index} = true :=\n  {proof}\n")
        return index

    count(tree)
    start = sum(1 << (N*i + j) for i in range(3) for j in range(3) if i != j)
    root = emit(tree, start, 0)
    print(stats, len(blocks), "blocks")
    return """import Order67G11CoreSizeNineCheck

/-! Nine-position decision tree. Each block is checked by the kernel,
and internal nodes combine the two child theorems at the exact masks. -/
namespace Erdos151.Order67.G11Core.Nine
set_option maxRecDepth 100000
set_option maxHeartbeats 0

""" + "\n".join(blocks) + f"""
def plan : Plan := tree{root}

theorem plan_valid : valid (initial 9) 0 plan = true := ok{root}

#print axioms plan_valid
end Erdos151.Order67.G11Core.Nine
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    tree = solve(TRIPLES[0], 0, 3)
    text = render(tree)
    path = Path(__file__).with_name("Order67G11CoreSizeNineData.lean")
    if args.write:
        path.write_text(text, encoding="utf-8", newline="\n")
    if path.read_text(encoding="utf-8-sig") != text:
        raise ValueError(f"Certificate mismatch in {path}")


if __name__ == "__main__":
    main()
