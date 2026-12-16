"""Produce a deterministic per-shard report from a completed run."""

from pathlib import Path
import hashlib
import os

if not __debug__:
    raise RuntimeError("assertions required")
out = Path(os.environ.get("OUT", "run9"))
print("degree shard generated eligible hard retained retained_sha256 exchanged exchanged_sha256")
for d in (5, 6, 7):
    for i in range(16 if d == 5 else 128):
        p = out / str(d) / str(i)

        def data(ext):
            return p.with_suffix(ext).read_bytes()

        def counts(ext):
            return list(map(int, data(ext).split()))

        def digest(ext, n):
            b = data(ext)
            assert len(b) == 13 * n and b.count(b"\n") == n
            return hashlib.sha256(b).hexdigest()

        g, e, h, r = counts(".done")
        assert g >= e >= h >= r >= 0
        tail = ["-", "-"]
        if d > 5:
            a, b = counts(".stat2")
            assert a == r and 0 <= b <= a
            tail = [b, digest(".final", b)]
        print(d, i, g, e, h, r, digest(".g6", r), *tail)
