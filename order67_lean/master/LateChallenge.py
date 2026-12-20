"""Extract three challenge sets per matrix. Lean checks their properties."""
from itertools import combinations
from pathlib import Path
from re import findall
from ast import literal_eval

root = Path(__file__).resolve().parent
rows = [literal_eval(x) for x in findall(r"def graph\d+ : Rows := (.*)",(root / "LateCap.lean").read_text())]

def bits(m):
    while m:
        i = m & -m
        yield i.bit_length()-1
        m -= i

def challenge(g):
    elig = sum(1<<i for i,r in enumerate(g) if r.bit_count() <= 6)
    def edge(m):
        return any(g[i] & m for i in bits(m))
    masks = {}
    for Q in combinations(range(14),7):
        m = sum(1<<i for i in Q)
        if edge(m & elig) or any(edge(m & g[i]) for i in Q):
            continue
        if not m & elig:
            return (m,m,m)
        masks[m & elig] = m
    for i,j,k in combinations(masks,3):
        if not ((i&j)|(j&k)|(k&i)):
            return masks[i],masks[j],masks[k]
    raise ValueError(g)

assert len(rows)==214
with (root / "LateChallenge.lean").open("w") as out:
    print("""import order67_lean.master.LateBare
import order67_lean.master.LateCap

namespace Erdos151.Order67.Master.Region14
""", file=out)
    for i,g in enumerate(rows):
        x,y,z=challenge(g)
        print(f"theorem graph{i}_tests : HasTests graph{i} := ⟨{x},{y},{z},by decide +kernel⟩",file=out)
    print("\nend Erdos151.Order67.Master.Region14",file=out)
