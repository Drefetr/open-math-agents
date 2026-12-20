"""External check of the Round 17 replay files. No input to the Lean proof."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
R = Path(sys.argv[1]).resolve()
D = Path(sys.argv[2]).resolve()
expected = {
    R / "Gen.cpp": "a0f0f1ff92b663282ef02b70f868aba54099b0467639f736d02ba248f07b0fee",
    R / "Match.cpp": "be17ba9e5e1179e3c8db362cb4f3eb2b654eb3f83540d5b5af0a09bc97ad13c1",
    R / "Audit.py": "628f1d016fa443cef23904f3129b4a6148b8d14454a203993c2c9d567ecd125b",
    R / "Verify.py": "08940ee624f1a962c34446d8a073f102d9ac143d227603f7672dd46d9d9990a6",
    R / "Prices.json": "5e0c13f4587a3529f2b436f05fbabfeecde3b12773a85289cb9a82ca67f0d0c6",
    D / "seeds": "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a",
    D / "catalogue": "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c",
    D / "raw": "5bf16e9a630aa8f26b2f806dc54241810491959406619370e9a47d98c79d8581",
    D / "filtered": "d785c2ea1f5073a9eac021113def19675d98f13bb6fa3c8ee6c904d331322c73",
}
for file, digest in expected.items():
    assert sha256(file.read_bytes()).hexdigest() == digest, file
    print(file.name, digest, flush=True)

rates = {tuple(k): v for *k, v in json.loads((R / "Prices.json").read_text())}
sentinels = {k: v for k, v in rates.items() if k[0] < 0}
assert sentinels == {(-1, 0, 0, 0): 7426554, (-3, 0, 0, 1): 27834010}
assert rates.get((-2, 0, 0, 1), 0) == 0
assert rates[0, 3, 2, 0] == 11950251 and rates[3, 0, 2, 3] == 74081967
print("A 7426554, B absent (0), C 27834010")


def lines(path):
    with path.open() as f:
        for line in f:
            yield tuple(map(int, line.split()))


matrices = Counter()
small = set()
for g in lines(D / "catalogue"):
    d = len(g)
    matrices[d] += 1
    if d <= 9:
        small.add(g)
assert matrices == {8: 7, 9: 61, 10: 882, 11: 14002, 12: 278316}
seen, masks = set(), Counter()
for line in lines(D / "seeds"):
    d = line[0]
    g = line[1:d+1]
    h, slack, forced, n, *paths = line[d+1:]
    assert d in (8, 9) and g in small and 0 <= h < 1 << d and slack >= 0 and len(paths) == n
    assert forced & ~h == 0
    must = 0
    for i, adj in enumerate(g):
        p, j = adj.bit_count(), (adj & h).bit_count()
        heavy = h >> i & 1
        bad = (p, j) in {(3, 0), (4, 0), (4, 1), (4, 2)}
        if not heavy:
            assert p <= 4 and (p <= 3 and p-j <= 1 if d == 8 else not bad)
        if (d == 8 and heavy and bad) or (d == 9 and p == 5):
            must |= 1 << i
    assert forced == must
    masks[d] += 1
    seen.add(g)
assert masks == {8: 393, 9: 6198} and seen == small
print("matrix counts", sorted(matrices.items()), "seed counts", sorted(masks.items()))

for path, counts in [("raw", [216542, 300413, 145434, 324676, 26]),
                     ("filtered", [10305, 41509, 31588, 113503, 22])]:
    by_degree = Counter()
    prev = ()
    for row in lines(D / path):
        d, ts = row[0], row[1:]
        assert d == len(ts) and list(ts) == sorted(ts)
        assert path == "raw" or prev < row
        by_degree[d] += 1
        prev = row
    assert by_degree == dict(enumerate(counts, 8))
    print(path, sum(by_degree.values()), flush=True)
for name, data in [("Audit.py", ["raw", "filtered"]), ("Verify.py", ["filtered"])]:
    subprocess.run([sys.executable, "-B", R / name, *(D / k for k in data)], check=True)
