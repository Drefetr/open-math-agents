"""Independent integer certificate for the individual order-32 floor.

Run with python3 -B Path.py, optionally passing a previously generated
critical_transfer/round3/Seeds.py output file. See Path.md.
"""
import hashlib
import subprocess
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "simultaneous_selection/round5"))
import PathRank as old

# Number of vertices of degree >= 9 among the eleven. Five equalities
# followed by six upper bounds, all at scale 10,000.
PRICE = (
    (21818, 0, 0, 0, 0, -909, 0, 0, 0, 0, 0),
    (14367, 83412, 6179, -976, 0, -752, -1941, 0, 0, -407, 0),
    (8844, 71877, 6055, -1037, -1500, -806, -1869, 0, 0, -668, -1633),
    (4436, 63232, 7790, -1062, -733, -892, -1831, -543, 0, -518, -1594),
    (-918, 59377, 11608, -1293, -517, -978, -1671, -598, 0, -583, -2411),
    (-6632, 54700, 13708, -1606, -275, -1039, -1894, -1059, -397, -369, -2079),
    (-15093, 52400, 12537, -804, -835, -1397, -2257, -636, 0, -704, -2107),
    (-13271, 43849, 10326, -408, -1467, -1467, -2011, -505, 0, -1196, -2283),
    (-18443, 40844, 12551, -362, -2000, -1351, -2070, -543, 0, -1622, -2724),
    (-24719, 37634, 15294, -294, -2353, 0, -2353, -588, 0, -1765, -2941),
    (-31250, 33750, 0, 0, -2500, 0, 0, -625, 0, -20625, -3125),
    (0, 29333, 0, 0, 0, 0, 0, -667, 0, 0, 0),
)


def read_seeds(path):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    assert hashlib.sha256(data).hexdigest() == old.DIGEST == (
        "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a")
    for line in data.splitlines():
        d, *items = map(int, line.split())
        m, slack, forced, count, *paths = items[d:]
        assert len(paths) == count
        yield d, items[:d], m, paths


def eleven_columns(seeds):
    # d in Q. l,h are the numbers of light and heavy neighbours in the
    # eleven-set. a,b,c are internal LL,HH,LH link edges on these positions.
    cols = set()
    for d, G, m, paths in seeds:
        for s in range(1 << d):
            if s.bit_count() < 5:
                continue
            H, L = s & m, s & ~m
            a = b = c = 0
            for i, g in enumerate(G):
                if (L >> i) & 1:
                    a += (g & L).bit_count()
                    c += (g & H).bit_count()
                elif (H >> i) & 1:
                    b += (g & H).bit_count()
            cols.add((d, L.bit_count(), H.bit_count(), a//2, b//2, c))
    for d in range(8, 14):
        for k in range(5 if d <= 9 else min(10,d)+1):
            for l in range(k+1):
                h = k-l
                for a in range(1 + min(l*l//4, l//2 if d == 8 else l*2)):
                    for b in range(1 + h*h//4):
                        top = min(l*h, (3 if d == 8 else 4)*l-2*a,
                                  (d-4)*h-2*b, k*k//4-a-b)
                        for c in range(top+1):
                            cols.add((d, l, h, a, b, c))
    return cols


def verify_drop(seeds):
    cols = eleven_columns(seeds)
    assert len(PRICE) == 12
    lower_bounds = []
    for t, prices in enumerate(PRICE):
        assert len(prices) == 11 and max(prices[5:]) <= 0
        f = 11-t
        for d, l, h, a, b, c in cols:
            L, H = d == 8, d > 8
            if l > f-L or h > t-H:
                continue
            row = (L, H, L*h-H*l, L*c-2*H*a, H*c-2*L*b,
                   L*(2*l*l-f*l-2*a), L*(2*l*h-t*l-c),
                   H*(2*h*h-t*h-2*b), H*(2*l*h-f*h-c),
                   L*(l*h-f*h-c)+H*l*l, H*(l*h-t*l-c)+L*h*h)
            assert sum(p*x for p,x in zip(prices,row)) <= 10000*(2*d-8-l-h)
        lower = prices[0]*f + prices[1]*t
        assert lower > 220000
        lower_bounds.append(lower)
    print("Eleven-set columns", len(cols), "lower numerators", lower_bounds)


def verify(path):
    seeds = list(read_seeds(path))
    old.check_seeds(path)
    verify_drop(seeds)
    # Residual path rank as in PathRank.py with actual n, F and new drops.
    drops = (0,8,14,18,24,26,28,28,28,28,26,24,22)
    for i in (1,2):
        fees = [old.gain(k,i) for k in range(6-i,13)]
        assert fees == sorted(fees)
        print("Path fees", i, fees)
    n = 32
    assert 3*2596 > 1524*20 - 760*n
    values = []
    for r in range(2, n-20+1):
        for heavy in range(1+(r==2)):
            up = max(1524*20 - 760*(n-r) +
                     sum(760 + old.gain(k,i) + 1524*(8-k)
                         for k,i in zip(K,(1,2,1)))
                     for K in product(range(max(4,8-r),13),repeat=3)
                     if K[0]>=5 and K[2]>=5
                     and (r!=2 or heavy or K.count(6)<=1)) // 1524
            assert up < drops[r]+2*heavy
            values.append(up)
    print(n, "F <= 20, upper drops", values)
    assert 64*32 > 102*20
    print("Single witness on 32 vertices: F >= 22")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        verify(Path(sys.argv[1]))
    else:
        assert len(sys.argv) == 1
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "seeds"
            subprocess.run([sys.executable, "-B", str(old.SEEDS), str(path)], check=True)
            verify(path)
