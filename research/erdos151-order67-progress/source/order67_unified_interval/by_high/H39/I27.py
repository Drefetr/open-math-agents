"""27 positions, 40 exterior vertices. Run with Python 3.10+ and GNU C++17."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Re-enable assertions")
HERE = Path(__file__).resolve().parent
UNIFIED = HERE.parents[1]
# Imported private-group inequalities in inactive_recurrence/Coverage.md
CAP = {8:(17,[21]), 9:(13,[18,26,30]), 10:(8,[24,30,33,35]),
       11:(5,[22,26]), 12:(2,[]), 13:(0,[])}
PRICES = {8:7, 9:22, 10:27, 11:27, 12:-65}


def hall():
    floor = {}
    for d, (top, limits) in CAP.items():
        bounds = []
        for i in range(top+1):
            q = 40-top+i
            cap = limits[i] if i < len(limits) else d*min(5,14-d)
            bounds.append(12*(q+max(q, 2*q-cap)))
        floor[d] = min(bounds)
        price = 24*d-PRICES.get(d, 0)
        assert price >= 185
        assert (13-d)*price+269*(d-8)-floor[d] <= 349
    assert list(floor.values()) == [576,696,828,936,1080,1284]

    # Only k = 2 with both edges bare needs a payment.
    def pay(d, p):
        return Fraction(max(0, floor[d+1]-floor[d]-24*(13-p)), 13-d)

    worst = 0
    for a, b in product(PRICES, repeat=2):
        target = PRICES[a]+PRICES[b]-30
        assert 24 >= target
        assert pay(a,b)+pay(b,a) >= target
        # The edge from the first endpoint to the common position is bare.
        # The second endpoint can be inserted at the first if its edge is marked.
        if a >= 9:
            worst = max(worst, target-12-pay(a,b))
        # With both blocked the common position has inner degree at least ten.
        if min(a,b) >= 9 and a+b-1+10 <= 27:
            worst = max(worst, target-12)
    assert worst == 3
    checks = 0
    for k in range(14):
        for row in combinations_with_replacement(PRICES, k):
            for j in range(k+1):
                if k == 2 and not j:
                    continue
                eta = max(0, sum(row)-27+k-j)
                single = max(0, sum(row[:j])-2*eta)
                assert 60*eta + 24*single >= 5*(sum(PRICES[d] for d in row)-30)
                checks += 1
    rhs = 27*349 + 40*30
    assert rhs == 10623 and 269*34+(2*269-8*worst)*3 == 10688 > rhs
    print(checks, 'ordinary Hall checks plus the two-bare case, B <= 2', flush=True)


def compile_run(path, root, *args):
    binary = root/path.stem
    run(['g++', '-O3', '-std=c++17', str(path), '-o', str(binary)], check=True)
    return check_output([str(binary), *args], text=True)


def alternate(root):
    # Independent replay via the original four-class recursion with reverse matching.
    path = UNIFIED/'active_contacts/round3/Weighted.cpp'
    code = path.read_text()
    assert sha256(code.encode()).hexdigest() == 'cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85'
    assert code.count("42-a-b-c") == 2 and code.count("prepare();") == 1
    code = code.replace('42-a-b-c', '40-a-b-c').replace(
        'prepare();', 'floorWeight[5]=8; floorWeight[6]=13; floorWeight[7]=floorWeight[8]=0; prepare();')
    src = root/'Alternate.cpp'
    src.write_text(code)
    # Pass 1 to disable the original equality cut, which applies only to its B=0.
    lines = compile_run(src, root, '1', '101').splitlines()
    assert [s for s in lines if s.startswith('H ')] == ['H 101 0 2 15 23 0']
    assert [s for s in lines if s.startswith('1 ')] == ['1 0 1 4 0']
    print('Independently reproduced both the histogram and the singleton row')


if __name__ == '__main__':
    hall()
    with TemporaryDirectory() as out:
        work = Path(out)
        print(compile_run(HERE/'Weight27.cpp', work), end='', flush=True)
        alternate(work)
