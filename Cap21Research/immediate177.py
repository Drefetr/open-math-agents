"""Audit the sorted subset inequalities for the recorded prefixes."""
from collections import Counter
from itertools import accumulate

from pathlib import Path
import re

from live177 import archived, verify
from search_fourth177 import endpoints as four
from search_fifth177 import endpoints as five, grade, mix
from search_sixth177 import endpoints as six, extensions, state_text, validate, crossing, light, support


def fees(rows, den, prefix):
    slack2 = verify(rows, den)[2][0]
    pending = Counter()
    for n, role, x, _ in rows:
        if role in ("pre", "last"):
            pending[role, tuple(x[:6])] += n
    capacities = []
    for j in range(len(prefix)+1):
        h = max(grade(y) for (role, y), n in pending.items() if n and role == "pre")
        assert sum(pending.values()) == den*(36-j)
        losses = Counter()
        for (_, (_, b, _, q, _, _)), n in pending.items():
            losses[max(0, (3*(q-8)+2*b-26-h+2)//3)] += n
        for ell, cap in enumerate(accumulate(sorted(capacities), initial=0)):
            demand = sum(n*max(0, r-j+ell) for r, n in losses.items())
            yield j, ell, 2*demand, slack2+2*den*cap
        if j < len(prefix):
            state = prefix[j]
            assert grade(state) == h
            pending["pre", state] -= den
            assert pending["pre", state] >= 0
            _, b, a, _, e, B = state
            assert 0 <= b-B <= a
            capacities.append(8+e+a-(b-B))



SOURCE = Path(__file__).parent / "lean"


def replay(archive, name, expected):
    prefix_count, n_pairs, bad_counts = expected
    totals = Counter()
    charges = []
    for index, (*prefix, pair) in archive():
        assert len(prefix) == prefix_count and grade(prefix[1]) == 4
        top = pair[0][4]
        for side, (*_, den, rows) in zip(("Top", "Zero"), pair):
            key = f"{name}{side}{index}_177"
            charges.append(f"  excess {den} {key}Hosts {key}Entries {state_text(prefix[0])}")
        for x in range(top+1):
            d, rows = mix(pair[-1][-2:], pair[0][-2:], top, x)
            tests = list(fees(rows, d, prefix))
            assert len(tests) == (prefix_count+1)*(prefix_count+2)//2
            failed = [(j, i) for j, i, l, r in tests if l > r]
            assert (1, 0) in failed
            totals.update(failed)
    lean = (SOURCE / f"Immediate{name}.lean").read_text()
    assert lean.split("Bills : List ℤ := [\n")[1].split("]")[0] == ",\n".join(charges)
    assert totals == dict(zip([(1, 0), (1, 1), (2, 0), (3, 0), (2, 1), (2, 2), (3, 1), (3, 2)],
                              [n_pairs, *bad_counts]))
    print(name, "deletion archive,", len(charges), "endpoints,", n_pairs,
          "mixtures fail at j = 1 and ell = 0")


def adjusted(key, name_d, expected_d, slack2):
    lean = (SOURCE / "Immediate177.lean").read_text()
    den = int(re.search(rf"def {name_d} : ℤ := (\d+)", lean).group(1))
    assert den == expected_d
    rows = archived("Immediate177", key)
    assert verify(rows, den)[2][0] == slack2
    *prefix, pair = dict(six())[5]
    assert pair[0][:4] == ("00", (5, 5), 0, 38)
    for name, state in zip("root second third fourth fifth sixth".split(), prefix):
        assert f"def {name} : State := {state_text(state)}" in lean
    assert prefix[-1] in extensions(rows, den, prefix[:-1])
    assert support(rows)[:2] == (0, 0) and crossing(rows) == 0 and light(rows) == 38*den
    validate(rows, den, (5, 5), "00", True)
    mass = Counter()
    for n, role, state, _ in rows:
        if role == "pre":
            mass[grade(state)] += n
    assert min(map(grade, prefix)) > 0
    assert sum(n for g, n in mass.items() if g > 0) == 6*den and mass[0] > 0
    tests = list(fees(rows, den, prefix))
    assert len(tests) == 28 and all(l <= r for _, _, l, r in tests)
    print("Reweighted (5,5), H = Z = X = 0, A = 38, all 28 subset fees pass, denominator", den, "slack2", slack2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    replay(four, "Fourth", (4, 1867, [1864, 1183, 953, 690, 218, 11, 2]))
    replay(five, "Fifth", (5, 1867, [1867, 1183, 953, 670, 212, 8, 2]))
    replay(six, "Sixth", (6, 1848, [1841, 1084, 946, 560, 122, 18, 4]))
    adjusted("Adjusted177", "denom", 40, 56)
    adjusted("Tight177", "tightDenom", 128, 0)
