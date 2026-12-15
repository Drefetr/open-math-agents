"""Replay the elementary G11 arithmetic against the Lean profile literals.

Usage: python Order67Generalisation12ElementaryReplay.py path/to/G11/bounds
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
    (12, 55, 61, [21550, 22750, 24060, 25160, 26200, 28350, 26880]),
    (12, 55, 59, [20461, 22748, 24081, 25519, 26704]),
]:
    assert ", ".join(map(str, target)) in scan.read_text("utf-8-sig")
    actual = [table[s, q] for q in range(low, top + 1)]
    assert all(x >= y for x, y in zip(actual, target, strict=True))
    print("cap", s, "orders", low, "through", top, "P31", actual, "required", target)
    if top in (53, 61):
        assert table[s, top + 1] == 10**9
        print("first excluded order", top + 1)
