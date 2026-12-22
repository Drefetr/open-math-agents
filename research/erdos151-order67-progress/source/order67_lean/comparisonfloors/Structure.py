"""Arithmetic for catalogue-free deductions in Structure.md. Run with -B."""
from hashlib import sha256
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
source = Path(__file__).resolve().parents[2] / "order67_lower"
assert sha256((source / "Order67LowerFloors.py").read_bytes()).hexdigest() == (
    "3d60ee3c9d2e528357a54d816c27580891dccce3c353584cc552ad2acd538b99")
sys.path.insert(0, str(source))
from Order67LowerFloors import propagate

T = propagate({})
T57 = propagate({(11, 47): 168})  # Elementary improvement only.


def budget(s, n, m, a, c, T=T):
    assert T[s][n] == m
    C = {d: d*d + T[s-1][n-1-d] - a*d - c for d in range(s+1)
         if n-1-d in T[s-1]}
    assert min(C.values()) >= 0
    return (n-2*a)*m - n*c, C


def check48():
    b, C = budget(11, 48, 179, 4, 149)
    assert b == 8 and C[7] == C[8] == 0
    assert 2*179-7*48 == 22 and 48-22 == 26
    assert [179-T[10][47-d]-7*d for d in (7, 8)] == [2, 6]
    b39, C39 = budget(10, 39, 117, 2, 105)
    assert b39 == 0 and {d for d in C39 if C39[d] == 0} == {5, 6}
    assert 2*117 == 6*39
    assert 6*5+2*1 - (22-1-6)*2 == 2
    for loose in range(3):
        required = 15-loose*(loose-1)//2
        walks = (6-loose)*5+loose*4
        assert (walks < 2*required) == (loose == 1)
    triples = [(q, l, t0) for q in range(0, 9, 2) for l in range(q+1)
               for t0 in range(1+(8-q)//2)
               if 2*(22-l-t0) <= 5*(l-(l<q))]
    assert triples == [(6, 6, 1), (8, 7, 0), (8, 8, 0)]
    assert 2*(22-7) == 5*6 and 6-2 > 0
    assert 2*(22-6-1) == 5*6 and (22-6-1-6) % 2 == 1
    assert 5*8-2*14 == 12
    assert all(h*h >= 3*h-2 and ((h*h == 3*h-2) == (h in (1, 2))) for h in range(6))
    assert [k for k in range(9) if 5*12-4*14+2*k >= 3*12-2*8] == [8]
    assert 12-8 == 4 and 2*(8-2-1)-2*4 == 2
    print("T11(48) >= 180, loose-vertex triples", triples)


def check57(T=T57):
    budget57, C = budget(12, 57, 247, 6, 195, T)
    assert budget57 == 0 and {d for d in C if C[d] == 0} == {8, 9}
    assert 2*247 - 8*57 == 38 and 57-38 == 19
    assert [247-T[11][56-d] for d in (8, 9)] == [68, 79]
    assert (4*8+4*9, 2*8+7*9) == (68, 79)
    # Sum over the first hop x -> u, excluding y=x and y adjacent to x.
    walks = 4*(4*4+4*2+8*4) + 4*(2*4+7*2+9*2)
    upper = walks - 68 - 4*(2*8-1)
    assert upper == 256
    assert 19-1-4 == 14 and 4*3+4*1 == 16 and 4*1 == 4
    for w in range(9):
        low = 2*68 - 247 + T[10][57-2-2*8+w]
        for b in range(min(4, w)+1):
            assert 2*(low+(w-b)*(w-1)) >= 12+22*w-b
    lower = 12*14 + 22*16 - 4
    assert lower == 516 > 2*upper
    print("T12(57) >= 248, twice the local score >=", lower, "but <=", 2*upper)


def check49():
    budget49, C = budget(11, 49, 191, 5, 152)
    assert budget49 == 1 and {d: v for d, v in C.items() if v <= 1} == {7: 0, 8: 0, 9: 1}
    assert 191-T[10][48-9] == 74 > 9*8
    assert 2*191 - 7*49 == 39 and 49-39 == 10
    assert [191-T[10][48-d] for d in (7, 8)] == [53, 63]
    assert (3*7+4*8, 1*7+7*8, 2*7+6*8) == (53, 63, 62)
    assert (10*3+1) % 2 == 1
    for w in range(8):
        low = 2*53 - 191 + T[9][49-2-2*7+w]
        for b in range(min(w, 1)+1):
            assert low+(w-b)*(w-1) >= 5+9*w
    for e in range(2):
        walks = 3*(3*3+4*1+7*3)+(4-e)*(1*3+7*1+8*1)+e*(2*3+6*1+8*2)
        upper_without_k = walks-53-3*(2*7-1)
        lower = 5*(10-1-3) + 9*(3*2+e)
        assert upper_without_k == 82+10*e and lower-upper_without_k == 2-e
    assert 2+2*3+6*1 == 14 < 2*10
    print("T11(49) >= 192, e+k sums to 14 but must reach 20")


def effect():
    # Additional use when the historical T10 and elementary T12(51) inputs are supplied.
    strong = {(10, 37): 101, (10, 38): 110, (10, 39): 119, (12, 51): 178}
    original = propagate(strong)
    raised = propagate({**strong, (11, 49): 192})
    assert {n: v for n, v in raised[12].items() if v != original[12][n]} == {59: 276, 60: 290}
    assert raised[13] == original[13]
    print("With overlap inputs T12(59,60) rise to 276,290 and T13 is unchanged")
    # Catalogue-free version of the pointwise test in Decision.md.
    weak = propagate({(11, 47): 168, (11, 48): 180, (11, 49): 192, (12, 51): 178})
    assert [weak[12][n] for n in range(57, 61)] == [248, 261, 276, 290]
    theta = [0]*10+[6, 16, 30, 44]
    scores = [2*(k*k+weak[12][65-k])-8*k-theta[k] for k in range(14)]
    assert min(scores) == 560 and scores[8] == 560
    print("Without overlap inputs the selected order-66 minimum reaches 560 < 564")


if __name__ == "__main__":
    check48()
    check49()
    check57()
    effect()
