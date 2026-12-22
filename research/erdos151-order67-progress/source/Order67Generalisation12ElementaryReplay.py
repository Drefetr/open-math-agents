"""Replay the elementary G11 arithmetic against the Lean profile literals.

Usage: python Order67Generalisation12ElementaryReplay.py path/to/G11/bounds [output.tsv]
This checks integer certificates only. It cannot establish graph coverage.
"""
import gzip
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
bounds = Path(sys.argv[1]).resolve()
if not __debug__:
    raise SystemExit("Enable assertions")
source = root / "Order67Generalisation12Q55ProfileReplayLuna.lean"
scan = root / "Order67Generalisation12RawScan.lean"
cert = bounds / "cert14.txt.gz"
for file in [source, scan, cert, bounds / "elementary.py", bounds / "verify.py"]:
    print(file.name, hashlib.sha256(file.read_bytes()).hexdigest(), flush=True)
rows = [" ".join(re.findall(r"\d+", line)) for line in source.read_text("utf-8-sig").split("def q55CertifiedProfiles", 1)[1].split("\n]", 1)[0].splitlines()
        if line.strip().startswith("{ h :=")]
assert len(rows) == len(set(rows)) == 468
with tempfile.TemporaryDirectory() as tmp:
    profiles, data = Path(tmp) / "profiles", Path(tmp) / "cert"
    profiles.write_text("\n".join(rows) + "\n", encoding="ascii")
    data.write_bytes(gzip.decompress(cert.read_bytes()))
    replay = subprocess.check_output(
        [sys.executable, "-B", str(bounds / "verify.py"), str(profiles), "14", str(data)],
        text=True)
    assert replay.splitlines() == (bounds / "checked14.txt").read_text().splitlines()
    print(replay, end="")
    table = {}
    for line in data.read_text().splitlines():
        if line.startswith("13 10 "):
            _, _, s, n, *v = map(int, line.split())
            table[s, n] = v[31]
for s, low, top, target in [
    (11, 48, 53, [16726, 17018, 19339, 20757, 21751, 23882]),
    (12, 55, 60, [21550, 22750, 24060, 25160, 26200, 28350]),
    (12, 55, 59, [20461, 22748, 24081, 25519, 26704]),
]:
    assert ", ".join(map(str, target)) in scan.read_text("utf-8-sig")
    actual = [table[s, q] for q in range(low, top + 1)]
    assert all(x >= y for x, y in zip(actual, target, strict=True))
    print("cap", s, "orders", low, "through", top, "P31", actual, "required", target)

# A conservative dependency closure for the six wide rows. Projection may
# use all 51 output constraints even if only one coordinate is requested.
# Keep the first exclusion below each cap to justify discarded supports.
from collections import defaultdict
law = defaultdict(set)
law[0].add((0,))
for line in rows:
    h, den, cost, *weights = map(int, line.split())
    law[h].add(tuple(i for i, value in enumerate(weights) if value))
slopes = {}
values = {}
for line in gzip.open(cert, "rt"):
    if line.startswith("13 10 "):
        _, _, s, n, *v = map(int, line.split())
        slopes[s, n] = set(v[51::2])
        values[s, n] = v[:51]
needed = defaultdict(set)
for n in range(55, 61):
    needed[12, n].add(31)
for s in range(12, 6, -1):
    orders = sorted(q for j, q in needed if j == s)
    print("cap", s, "orders", orders, "coordinates", sum(len(needed[s,q]) for q in orders))
    if s == 7:
        break
    excluded = min(q for j, q in table if j == s-1 and table[j, q] == 10**9)
    for n in orders:
        if n < 14 or n*s//2 < 56:
            continue
        for d in range(min(n-1, s)+1):
            m = n-1-d
            for h in range(max(0,d-10), d+1):
                for support in law[h]:
                    if m + max(support) >= excluded:
                        needed[s-1, excluded].add(0)
                        continue
                    for k in support:
                        if m+k > 0:
                            needed[s-1, m+k].update(slopes[s,n])

if len(sys.argv) == 3:
    with Path(sys.argv[2]).open("w", encoding="utf8", newline="") as out:
        print("safe_cap", "order", "weight", "certificate_value", sep="\t", file=out)
        for (s, n), weights in sorted(needed.items()):
            for u in sorted(weights):
                value = values[s, n][u]
                print(s, n, u, "excluded" if value == 10**9 else value, sep="\t", file=out)
