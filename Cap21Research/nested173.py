"""Build the degree comparison in each punctured triangle-free graph.

All divisions here are integer floors. The Lean checker verifies both
the child comparisons and the affine minorants for every degree pair.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "Cap19Research/AdaptiveClosure"))
from comparison import certificate, pure_floor
from cert import Z


def data(m):
    fee = [100000000] * 21
    slopes, intercepts, slack = [], [], []
    for i in range(22):
        l = m - i - 1
        if l >= 160:
            slopes.append(0)
            intercepts.append(0)
            slack.append(0)
            continue
        a = min(21, certificate(20, l).slope)
        terms = [j * j + pure_floor(19, l - j - 1) - a * j for j in range(21)]
        b = min(terms)
        slopes.append(4 * a)
        intercepts.append(4 * b)
        slack.append(256 * pure_floor(20, l) - 256 * l * b // (l - 2 * a))
        for j in range(21):
            fee[j] = min(fee[j], 256 * (terms[j] - b) // (l - 2 * a))
    rate, pay = [], []
    # The slopes decrease with degree so exchanging edge endpoints
    # gives a lower bound on the sum of the lost degrees.
    for d in range(22):

        def score(r):
            p = min(fee[j] - r * (d - j) for j in range(min(d, 20) + 1))
            return (m - 1 - d) * p + r * d * (d - 1), r, p

        _, r, p = max(score(r) for r in range((rate[-1] if rate else 128) + 1))
        rate.append(r)
        pay.append(p)
    return slopes, intercepts, slack, fee, pay, rate


def line(m):
    _, _, slack, _, pay, rate = data(m)
    return [
        -256 * Z(21, m, d) + 2 * slack[d] - 2 * ((m - 1 - d) * pay[d] + rate[d] * d * (d - 1))
        for d in range(22)
    ]


def word(values):
    assert all(-(1 << 31) <= v < (1 << 31) for v in values)
    return "0x" + "".join(f"{v+(1<<31):08X}" for v in reversed(values))


def source(k):
    m = 172 - k
    cols = ",\n    ".join("unpack " + word(xs) for xs in data(m))
    return f"""import NestedCheck

namespace Erdos151.Cap21.Nested

def child{k} : Data :=
  ⟨{cols}⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
theorem valid{k} : Valid child{k} {m} := checked (by decide +kernel)

#print axioms valid{k}
end Erdos151.Cap21.Nested
"""


def summary(first, last):
    files = ["import NestedLine"] + [f"import Child173_{k}" for k in range(first, last + 1)]
    files += ["", "namespace Erdos151.Cap21.Nested", "set_option maxHeartbeats 8000000"]
    for k in range(first, last + 1):
        packed = word([-(-z // 256) for z in line(172 - k)])
        files += [
            "",
            f"def degree{k} := unpack {packed}",
            f"theorem line{k} : GoodLine {172-k} degree{k} := of_cost valid{k} (by decide +kernel)",
            f"#print axioms line{k}",
        ]
    return "\n".join(files + ["", "end Erdos151.Cap21.Nested", ""])


def render(out):
    for k in range(1, 28):
        (out / f"Child173_{k}.lean").write_text(source(k))
    for first in (1, 10, 19):
        (out / f"Lines173_{first}.lean").write_text(summary(first, first + 8))
