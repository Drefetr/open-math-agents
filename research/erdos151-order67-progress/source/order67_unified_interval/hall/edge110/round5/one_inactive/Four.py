"""Exact arithmetic and finite local signing checks for Four.md."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[4]
old = root / "hall/edge110/round4/four_bare"


def inputs():
    for path, digest in (
        (old / "Restore.md", "adde4b67a222b7bfedb6667e74a2cb9dbc704e0e8f822282d1275165d09c2379"),
        (old / "Mixed.md", "bb91f65668c939a1277a91a1ffd40685745c644cba32bd9d93d6e4a6f39cf1f9"),
        (old / "Mixed.py", "3e95d115280315c699b628319304671548db95e4b1788bb113010c9c484a7d12"),
        (root / "inactive_recurrence/closure43/Tight.md", "38e4b7456ec1e886ca0c9a0d580b70cb0b7c60ea803399bbb66bbac2b1bdcb50"),
        (root / "integration/round4/Transfer25.md", "affe62d4356b6da7340add611018b28706158c966e105da2f7e8a631a3f589f3"),
    ):
        assert sha256(path.read_bytes()).hexdigest() == digest, path
    subprocess.run([sys.executable, "-B", str(old / "Mixed.py")], check=True)


def prices():
    cap = 19770 + 102*4 - 660*28 - 78*15
    assert cap == 528 and 102*8 - 168 > cap
    rows = []
    for q in range(1, 42):
        for r in range(min(q, 13)+1):
            for t in range(max(0, 8-r), 14-r):
                for cut in range(3*q+2, 7*q+1):
                    charge = 102*(cut-r)-168*q+max(0, 102*t-168)
                    if charge <= cap:
                        assert r == q and cut == 3*q+2 and charge > cap-450
                        rows.append((q, t))
    assert rows == [(5, 3), (6, 2), (7, 1), (7, 2), (8, 0),
                    (8, 1), (8, 2), (9, 0), (9, 1)]
    assert all(4*(2*q-2) > q*q for q in (5, 6))
    print("price survivors (q,t)", rows)


def triangle_free(n):
    pairs = list(combinations(range(n), 2))
    for bits in product(range(2), repeat=len(pairs)):
        E = {p for bit, p in zip(bits, pairs) if bit}
        if all(not E.issuperset(combinations(tri, 2))
               for tri in combinations(range(n), 3)):
            yield E


def proper(n, E):
    return [v for v in product(range(2), repeat=n)
            if all(v[i] != v[j] for i, j in E)]


def compatible(a, b):
    # Entries correspond to common exterior positions, starting with y.
    return any(all(len({u, v, s}) == 2 for u, v in zip(a, b))
               for s in range(2))


def local():
    regular = proper(3, {(1, 2)})
    assert len(regular) == 4
    for common in (1, 2):
        for b in product(range(2), repeat=common):
            assert sum(not compatible(a[:common], b) for a in regular) <= 1
        assert sum(len(set(a[:common])) == 1 for a in regular) >= 2

    tested = 0
    for common in range(1, 5):
        # Relabel the shared independent positions first, with y first.
        rows = [proper(4, E) for E in triangle_free(4)
                if not any(v < common for _, v in E)]
        assert all(rows)
        for P, Q in product(rows, repeat=2):
            tested += 1
            assert any(compatible(a[:common], b[:common])
                       for a, b in product(P, Q))

    odd = 0
    for E in triangle_free(5):
        if not proper(5, E):
            odd += 1
            assert len(E) == 5
            assert all(sum(i in e for e in E) == 2 for i in range(5))
            assert all(proper(5, E-{e}) for e in E if 0 in e)
    assert odd == 12
    print("ordered four-position link pairs", tested, "odd five-position links", odd)


if __name__ == "__main__":
    inputs()
    prices()
    local()
