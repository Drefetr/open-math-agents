"""Individual order-33 witness bound. See Path33.md. Run with assertions."""
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "by_high/H35"))
import Path as p32

# Same coordinates, signs and scale as the order-32 eleven-set certificate.
PRICE = (
    (50000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (42000, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2000),
    (21336, 77578, 8344, -764, -1975, 0, -4204, 0, -1210, 0, 0),
    (14749, 59999, 6500, -1000, -1313, 0, -3625, 0, -1250, 0, 0),
    (-2256, 70488, 13793, -1417, -1318, 0, -3529, -245, 0, 0, -1473),
    (5742, 42814, 8298, -1810, -545, 0, -1837, -951, -874, -518, -1573),
    (-13256, 51883, 12252, -733, -1099, -914, -2093, -563, 0, -742, -2225),
    (-10830, 42732, 9657, -386, -1717, -973, -1760, -460, 0, -1459, -2489),
    (-16974, 40337, 12621, -345, -2000, -276, -897, -517, 0, -1448, -2690),
    (-24719, 37634, 15294, 0, -2353, 0, 0, -588, 0, -1765, -2941),
    (-31250, 33750, 0, 0, -2500, 0, 0, -625, 0, -20625, -3125),
    (0, 29333, 0, 0, 0, 0, 0, -667, 0, 0, 0),
)


def pass_one(seeds):
    # This implication is checked on the unfiltered list. It is proved
    # in Path33.md that every light-light edge has such an orientation.
    out = []
    covered = 0
    for d, graph, m, paths in seeds:
        if d == 8:
            ok = True
            for i, N in enumerate(graph):
                if m >> i & 1:
                    continue
                good = N.bit_count() == 3 and N & ~m == 0
                if all(X >> i & 1 for X in paths):
                    assert good
                    covered += 1
                ok &= good
            if not ok:
                continue
            assert 8-m.bit_count() <= 3
        out.append((d, graph, m, paths))
    assert covered == 64
    print("Covered light incidences", covered, "retained seeds", Counter(d for d,*_ in out))
    return out


def stronger_drop(seeds):
    cols = p32.eleven_columns(seeds)
    assert len(PRICE) == 12
    lower = []
    for t, p in enumerate(PRICE):
        assert len(p) == 11 and max(p[5:]) <= 0
        f = 11-t
        for d, l, h, a, b, c in cols:
            L, H = d == 8, d > 8
            if l > f-L or h > t-H or (L and (l > 3 or a)):
                continue
            row = (L, H, L*h-H*l, L*c-2*H*a, H*c-2*L*b,
                   L*(2*l*l-f*l-2*a), L*(2*l*h-t*l-c),
                   H*(2*h*h-t*h-2*b), H*(2*l*h-f*h-c),
                   L*(l*h-f*h-c)+H*l*l, H*(l*h-t*l-c)+L*h*h)
            assert sum(x*y for x,y in zip(p,row)) <= 10000*(2*d-8-l-h)
        lower.append(f*p[0]+t*p[1])
    assert min(lower) == 245018 > 240000
    print("Stronger eleven-set lower numerators", lower)


def verify(path):
    p32.verify(path)
    assert 3*2596 > 1524*20-760*33
    # At r<=12 all old upper bounds can only fall. At r=13 the
    # residual order is 20, exactly as in the old r=12 test.
    upper = max(1524*20-760*20 +
                sum(760+p32.old.gain(k,i)+1524*(8-k) for k,i in zip(K,(1,2,1)))
                for K in product(range(5,13),range(4,13),range(5,13))) // 1524
    assert upper == 21
    drops = (0,8,14,18,24,26,28,28,28,28,26,24,22)
    for d in range(1,4):
        assert drops[13-d]+8*d-2*(d*d//3)-2*(4,7,10)[d-1] > 20
    assert min(drops[4:12]) > 20
    assert drops[11]-2*2+2 > 20
    seeds = pass_one(list(p32.read_seeds(path)))
    stronger_drop(seeds)
    assert 26-6+2 > 20 and 26-2*2 > 20
    assert 3*13-3 > 33
    cost = Counter()
    for d, graph, m, paths in seeds:
        bad = any((X | m).bit_count() < d for X in paths)
        price = sum(p32.old.LABEL[N.bit_count()][(N & m).bit_count()]
                    for i,N in enumerate(graph) if (m >> i & 1) == (d == 8))
        signed = price if d == 8 else -price
        loss = 64-102*(d-8)-signed
        assert loss <= 34*bad
        cost[d,bad] = max(cost[d,bad], loss)
    for d in range(10,14):
        assert -14*d >= 64-102*(d-8)
    assert 64*33-2*34 > 102*20
    print("Maximum shortfalls", dict(cost))
    print("Order 33 requires excess >= 22 and at least 143 edges")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        verify(Path(sys.argv[1]))
    else:
        assert len(sys.argv) == 1
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"seeds"
            subprocess.run([sys.executable, "-B", str(p32.old.SEEDS), str(path)], check=True)
            verify(path)
