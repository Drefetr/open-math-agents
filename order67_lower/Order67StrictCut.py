"""Replay the finite parts of the strengthened drop for live sets of size at most 38."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Enable Python assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import Order67G11CoreEight as eight


def light_links():
    rows = eight.codes(8)
    data = Path(eight.__file__).with_name('Order67G11CoreEightData.lean')
    block = re.search(r'^def codes8 : List Nat := (.+)$', data.read_text(), re.M)
    assert len(rows) == 7 and rows == json.loads(block.group(1))
    degrees = set()
    for code in rows:
        G = [{j for j in range(8) if (code >> (9*i+j)) & 1} for i in range(8)]
        for mask in range(256):
            S = {i for i in range(8) if (mask >> i) & 1}
            if any(len(G[i]) > 3 or len(G[i] & S) > 1 for i in S):
                continue
            d = len(S)
            t = sum(len(G[i] & S) for i in S) // 2
            assert d <= 6 and max(0, d-4) <= t <= min(2, d//2)
            if d == 6:
                assert all(len(G[i]) == 4 for i in range(8) if i not in S)
            degrees.add((d, t))
    print("Light link pairs", sorted(degrees))
    return degrees


def edge_cap(r, degrees):
    # Sum 1000*d - b*t*(3*d-r-3). The term multiplied by -b has
    # nonpositive sum because each triangle has degree sum at most r+3.
    return min(r*max(1000*d - b*t*(3*d-r-3) for d, t in degrees)//2000
               for b in range(1001))


def check_drop():
    degrees = light_links()
    cap = {r:edge_cap(r, degrees) for r in range(8, 18)}
    print("Light edge caps", cap)
    # c=2..10. For c=10 with no positive excess, use light degree at most 6.
    for c in range(2, 11):
        for s in range(5*c+1):
            lower = 8*c + 2*s - 2*(c*c//3)
            if s == 0:
                lower = max(lower, 2*c)
            assert lower >= (14 if c == 2 and s == 0 else 16)
    # c=11..17. A failure means drop <=14, hence s<=3 by cut >=11.
    # At s<=3 the stronger cut is >=12, hence s<=2.
    failures = []
    for c in range(11, 18):
        for s in range(3):
            for a in range(s+1):
                r = c-a
                lower = 8*r - 2*cap[r] - 8*a
                if lower <= 14:
                    failures.append((c, s, a, lower))
    assert failures == [(17, 2, 2, 14)]
    assert 8*15-2*cap[15]-8*2 == 14 and 2*cap[15] == 6*15
    # The exceptional 9-vertex 4-regular triangle-free link is impossible.
    assert 4*5 > 2*9 and 9 % 2 == 1
    print("Only equality case before the nine-vertex link argument", failures)


def check_strict():
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'strict')
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(HERE/'Order67StrictCut.cpp'), '-o', exe], check=True)
        subprocess.run([exe], check=True)
    check_drop()


if __name__ == '__main__':
    check_strict()
