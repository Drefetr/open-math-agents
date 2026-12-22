"""Prescribed path rank test. Python 3.10+, assertions, g++ for fresh seeds."""
from functools import cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Enable assertions")

ROOT = Path(__file__).resolve().parents[2]
SEEDS = ROOT / "critical_transfer/round3/Seeds.py"
DROPS = ROOT / "active_contacts/deletion_rows.py"
DIGEST = "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
PRICES = {2: (70, 77, 44), 3: (210, 170, 142, 108), 4: (276, 254, 232, 194, 144)}
LABEL = {2: (0, 0, 8), 3: (14, 14, 11, 8), 4: (0, 0, 0, 0, 8)}


def positions(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def links(k):
    if not k:
        yield ()
        return
    for G in links(k-1):
        for mask in range(1 << (k-1)):
            if not any(G[i] & mask for i in positions(mask)):
                yield tuple(N | (((mask >> i) & 1) << (k-1)) for i,N in enumerate(G)) + (mask,)


def cut(G, fixed):
    """A two-colouring with the first fixed positions all in the first class."""
    whole = (1 << len(G))-1
    for U in range((1 << fixed)-1, whole+1, 1 << fixed):
        if all(not N & (U if U >> i & 1 else whole ^ U) for i,N in enumerate(G)):
            return True
    return False


def fee(N, fixed):
    p = N.bit_count()
    if p > 4:
        return 0
    j = (N & ((1 << fixed)-1)).bit_count()
    return max(PRICES[p][j:])


@cache
def gain(k, fixed):
    if k >= 8:
        return 104*(k*k//4)+120*(k-fixed)
    best = -10**9
    for G in links(k):
        if fixed == 2 and G[0] & 2:
            continue
        if not all(G[:fixed]) or min(N.bit_count() for N in G[fixed:]) < 2:
            continue
        t = sum(N.bit_count() for N in G)//2
        val = 104*t + sum(fee(N, fixed)-156 for N in G[fixed:])
        if val > best and not cut(G, fixed):
            best = val
    return best


def drop_test():
    # Use a private module instance for the additional r = 11 test.
    spec = spec_from_file_location("drop_check", DROPS)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.DROP == (0,8,14,18,24,26,28,28,28,28,26)
    mod.DROP += (22,)
    checks = [mod.check_drop(11, h) for h in range(5)]
    assert checks == [0,1,20,717,15869]
    for k in range(11):
        assert k*k - k*k//4 >= 11*k-40
        if k <= 8:
            assert k*k - min(k*k//4, {6:8,7:10,8:12}.get(k,12)) >= 11*k-38
    for h in range(5,12):
        assert 11*(34+h) > 440-2*(11-h)
    for i in (1,2):
        fees = [gain(k,i) for k in range(6-i,13)]
        assert fees == sorted(fees)
        print("link fees", i, fees)
    # At n=31 three thirteens alone exceed the TenPrice slack budget.
    assert 3*(488+1680*5-104*37-276*13) > 1524*18-760*31
    maxima = []
    for r in range(2,12):
        n = max(26,19+r)
        # At r=2 a separate budget covers a heavy member of the omitted pair.
        for heavy in range(1+(r == 2)):
            best = max(
                sum(760 + gain(k,i) + 1524*(8-k) for k,i in zip(K,(1,2,1)))
                for K in product(range(max(4,8-r),13),repeat=3)
                if K[0] >= 5 and K[2] >= 5
                and (r > 2 or heavy or K.count(6) <= 1))
            up = (1524*18 - 760*n + 760*r + best)//1524
            assert up < mod.DROP[r] + 2*heavy
            maxima.append(up)
    assert maxima == [13,14,17,18,19,19,20,20,20,20,20]
    print("drop upper bounds (r=2 split)", maxima)


def check_seeds(path):
    data = Path(path).read_bytes().replace(b"\r\n", b"\n")
    assert sha256(data).hexdigest() == DIGEST
    start = {8:0,9:0}
    kept = start.copy()
    for line in data.splitlines():
        d,*fields = map(int,line.split())
        G = fields[:d]
        m,s,must,t,*paths = fields[d:]
        assert len(paths) == t
        start[d] += 1
        if any((m | X).bit_count() < d for X in paths):
            continue
        kept[d] += 1
        charge = sum(LABEL[N.bit_count()][(N&m).bit_count()]
                     for i,N in enumerate(G) if (m>>i & 1) == (d == 8))
        assert (charge if d == 8 else -charge) >= 64 - 102*(d-8)
    assert start == {8:393,9:6198} and kept == {8:39,9:431}
    for d in range(10,14):
        assert -14*d >= 64 - 102*(d-8)
    print("retained seeds", start, kept)
    result = [(n,E) for n in range(26,32) for E in (16,18) if 64*n > 102*E]
    assert result == [(26,16),(27,16),(28,16),(29,16),(29,18),(30,16),(30,18),(31,16),(31,18)]
    print("excluded (order, individual excess)",result)


if __name__ == "__main__":
    drop_test()
    if len(sys.argv) == 2:
        check_seeds(sys.argv[1])
    else:
        assert len(sys.argv) == 1
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp)/"seeds"
            subprocess.run([sys.executable, "-B", str(SEEDS), str(target)], check=True)
            check_seeds(target)
