"""Reconstruct the comparison data and replay all exact profile checks."""
from fractions import Fraction
import json
from pathlib import Path
import re

from cert import Z
from comparison import certificate, pure_threshold
from erosion import expense, score
from integer19 import main as integral_tests
from pressure import adjust, extended, untouched
from profile_check import check_failure, read, slacks
from variable import variable

ROOT = Path(__file__).resolve().parent


def tables():
    tables = re.findall(r"0x([0-9A-Fa-f]+)", (ROOT/"lean/Comparison19.lean").read_text())
    assert len(tables) == 3
    for index, table in zip((0, 2, 3), tables):
        # Low 12 bits encode the entry at m=0.
        packed = "".join(f"{certificate(18, m)[index]:03X}" for m in range(133, -1, -1))
        assert table == packed
    assert (pure_threshold(18), pure_threshold(19)) == (134, 147)
    assert min((Z(19, 147, d), d) for d in range(20)) == (19, 19)
    print("Three cap-18 tables agree. At cap 19 and order 147, min Z = 19 at d = 19.")


def witness(p, r, t, price, weighted):
    """Check one specified violating disjunction at the indicated price."""
    (C, n, q, beta, _), s, k, weights = read(p)
    assert (C, n, q, beta) == (19, 147, 19, 16)
    sigma = slacks(p)[9]
    assert sigma == 32 and 1 <= t <= k and price >= -8 and r >= 1
    cost = expense(C, q, beta, s, k, r, t)
    value = 0
    for row, mass in weights:
        if len(row) != 5 or not row[0] or score(C, row) < r:
            continue
        e = row[4]-8
        w = min(e, (score(C, row)-r+3)//3) if weighted else 1
        value += mass*(w-max(0, row[3]+w-e-price))
    budget = sigma + (8+price)*(t-1)
    assert value > budget and cost > sigma
    print(f"s={s} k={k} weighted={weighted} r={r} t={t} z={price}"
          f" price={value}>{budget} cost={cost}>{sigma}")
    return value, budget, cost


def old_cases():
    old = json.loads((ROOT/"residual.json").read_text())
    full = json.loads((ROOT/"integral.json").read_text())
    assert len(old) == 6
    print("C n q s k sigma unit_reject weighted_reject schedule_cost")
    for p, expected in zip(old+[full], (60, 216, 78, 152, 62, 111, 114)):
        assert check_failure(p) >= 0
        (C, n, q, beta, _), s, k, _ = read(p)
        basic = bool(untouched(p))
        stronger = bool(untouched(p, weighted=True))
        assert stronger == (C == 19)
        trace = variable(p, parity=False, use_D=False)
        assert trace["cost"] == expected and trace["rejected"]
        print(C, n, q, s, k, trace["sigma"], basic, stronger, trace["cost"])
    assert witness(full, 3, 7, 0, False) == (83, 80, 33)
    moved = adjust(old[1])
    assert check_failure(moved) >= 0 and not untouched(moved)
    assert extended(moved)[1:] == (0, Fraction(23065715, 49848), Fraction(242797, 49848))
    assert witness(moved, 4, 5, -7, True) == (Fraction(5664899, 124620), 36, 36)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tables()
    old_cases()
    integral_tests()
