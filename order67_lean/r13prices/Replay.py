"""Check a private copy of the archived inputs and compare regenerated Lean files."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from Generate import COUNTS, FILTERED, MAXIMA, main as regenerate, read_rows, word
from GenerateRates import PRICE_DIGEST, loadRates

HERE = Path(__file__).resolve().parent
SOURCES = {
    "Prices.json": PRICE_DIGEST,
    "replay.sh": "de4a84dd76899ca0be66116522690d1a905bcf5dcee11fb6e9c6808ec3deeb2d",
    "Gen.cpp": "a0f0f1ff92b663282ef02b70f868aba54099b0467639f736d02ba248f07b0fee",
    "Match.cpp": "be17ba9e5e1179e3c8db362cb4f3eb2b654eb3f83540d5b5af0a09bc97ad13c1",
    "Audit.py": "628f1d016fa443cef23904f3129b4a6148b8d14454a203993c2c9d567ecd125b",
    "Verify.py": "08940ee624f1a962c34446d8a073f102d9ac143d227603f7672dd46d9d9990a6",
}
INPUTS = {
    "seeds": "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a",
    "catalogue": "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c",
}
RAW = "5bf16e9a630aa8f26b2f806dc54241810491959406619370e9a47d98c79d8581"


def validate(path, digest):
    with path.open("rb") as f:
        h = sha256()
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    if h.hexdigest() != digest:
        raise ValueError(f"digest mismatch for {path}")
    print(path.name, digest, flush=True)


def build(src, links, tmp):
    for name, digest in INPUTS.items():
        validate(links / name, digest)
    for tool in ("Gen", "Match"):
        subprocess.run(["g++", "-std=c++17", "-O3", src / f"{tool}.cpp",
                        "-o", tmp / tool], check=True)
    raw, filtered = tmp / "raw", tmp / "filtered"
    with raw.open("wb") as f:
        subprocess.run([tmp / "Gen", links / "catalogue", links / "seeds", "123"],
                       check=True, stdout=f)
    validate(raw, RAW)
    with filtered.open("wb") as f:
        subprocess.run([tmp / "Match", raw], check=True, stdout=f)
    validate(filtered, FILTERED)
    subprocess.run([sys.executable, "-B", src / "Audit.py", raw, filtered], check=True)
    return filtered


def rejects(action, reason):
    try:
        action()
    except ValueError as e:
        if reason in str(e):
            return
        raise
    raise ValueError(f"missed mutation: {reason}")


def negatives(prices, filtered, tmp):
    source = json.loads(prices.read_bytes())
    wrong = tmp / "wrong.json"
    for extra, msg in [([[-4, 0, 0, 0, 9]], "invalid sentinel"),
                       ([source[0]], "duplicate key"),
                       ([[0, 1, 2, 2, True]], "invalid price entry"),
                       ([[0, 1, 2, 10, 5]], "invalid key"),
                       ([[3, 0, 2, 0, 11950251]], "invalid skew orientation"),
                       ([[1, 1, 2, 8, -1]], "negative threshold price")]:
        wrong.write_text(json.dumps(source + extra))
        rejects(lambda: loadRates(wrong), msg)
    bad = tmp / "missing"
    with filtered.open("rb") as f:
        f.readline()  # block8_0 is the first row alone
        bad.write_bytes(f.read())
    rejects(lambda: read_rows(bad), "row counts")
    rejects(lambda: word({}, 12, 100 * ((4 << 20) + (9 << 16)) + 99), "invalid token digits")
    changed = loadRates(prices)
    changed[0, 1, 33, 0] = 30000000
    ts = [1700] * 4 + [104860900] * 4
    score = 7426554 - 8 * (3 * 27834010 + (1 << 30))
    score += sum(word(changed, 8, t) % (1 << 36) for t in ts)
    if score != 16090514:
        raise ValueError("coefficient mutation did not turn the score positive")
    print("Mutation checks passed")


def compare(out):
    lines = []
    for path in sorted(out.glob("*.lean")):
        body = path.read_bytes()
        if (HERE / path.name).read_bytes() != body:
            raise ValueError(f"source differs: {path.name}")
        lines.append(f"{sha256(body).hexdigest()}  {path.name}\n")
    if "".join(lines).encode() != (HERE / "Generated.sha256").read_bytes():
        raise ValueError("unexpected generated manifest")
    print(f"{len(lines)} generated files match")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive", type=Path, help="private Round 17 round13 directory")
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--links", type=Path, help="digest-checked seeds and catalogue directory")
    inputs.add_argument("--filtered", type=Path, help="reuse verified filtered bytes")
    args = ap.parse_args()
    src = args.archive.resolve()
    for name, digest in SOURCES.items():
        validate(src / name, digest)
    with TemporaryDirectory(prefix="round13-") as path:
        tmp = Path(path)
        filtered = args.filtered or build(src, args.links.resolve(), tmp)
        validate(filtered, FILTERED)
        log = subprocess.check_output([sys.executable, "-B", src / "Verify.py", filtered], text=True)
        print(log, end="")
        reports = re.findall(r"^degree (\d+) columns (\d+) max score (-?\d+)$", log, re.M)
        if [(int(d), int(n), int(v)) for d,n,v in reports] != [
                (d, n, MAXIMA[d]) for d, n in COUNTS.items()]:
            raise ValueError("unexpected archived maxima")
        negatives(src / "Prices.json", filtered, tmp)
        regenerate(src / "Prices.json", filtered, tmp / "output")
        compare(tmp / "output")


if __name__ == "__main__":
    main()
