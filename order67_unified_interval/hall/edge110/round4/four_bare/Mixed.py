"""Arithmetic for Mixed.md, conditional on N >= 15. Run python3 -B Mixed.py."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "critical_transfer" / "round3"))
import Cap

if not __debug__:
    raise RuntimeError("Assertions required")


def check_score():
    # For the sole mixed high the four states are unhit, eligible,
    # bare singleton and ineligible multiple. The middle states both
    # stay put or become ineligible multiples when one anchor is added.
    score = (0, 30, 60, 90)
    transitions = ((0, 1, 2), (1, 3), (2, 3), (3,))
    assert max(score[j] - score[i] for i, row in enumerate(transitions)
               for j in row) == 60
    assert 90 - score[1] == 60
    assert [Cap.floor(d) for d in range(8, 14)] == [52, 63, 75, 84, 96, 113]
    assert all(Cap.floor(d, private=1) == Cap.floor(d)+1 for d in (9, 10))


def check_prices():
    for d, base in enumerate((30, 60, 60, 45, -200), start=8):
        for b in range(d-8+1):
            price = base - Fraction(51*b, 13-d)
            assert 18*d - price >= 102
            assert 6*d - price >= -6
            for deficit in range(14-d):
                assert ((13-d-deficit)*(60*d-price) + 660*(d-8)
                        - 51*b + 450*deficit <= 690 + 30*Cap.floor(d))
    assert 60 - 6*25 == -90


def check_total():
    budget = 25*690 + 42*60 + 51*8 - 660*28
    assert budget == 1698
    for m in range(1, 43):
        if m == 1:
            cut, bonus = 5, 5*60
        elif m == 2:
            cut, bonus = 9, 0
        else:
            cut, bonus = 3*m+2, 0
        extra = 102*cut - (90+78)*m + bonus
        if m <= 3:
            print("mixed", m, "excess", extra, "minimum charge", 15*78+extra)
        assert 15*78 + extra > budget
    print("budget at most", budget, "mixed impossible if N >= 15")


if __name__ == "__main__":
    check_score()
    check_prices()
    check_total()
