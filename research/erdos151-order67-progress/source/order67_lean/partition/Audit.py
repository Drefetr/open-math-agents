"""Read the Lean row literals back, independently expanding both sides to sets."""
import ast
from collections import Counter
import csv
import gzip
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "order67_unified_interval" / "by_high"
HEADER = ("H", "a", "E", "D", "e", "j")
PIN = "306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def expand(m):
    check(m >= 0, m)
    return {x for x, c in enumerate(bin(m)[2:][::-1]) if c == "1"}


def records(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream):
            k = tuple(int(row[c]) for c in HEADER)
            bits = expand(int(row.get("removed_mask") or row.get("removed_Xmask") or row["Xmask"]))
            check(bits, (path, k))
            yield k, bits, row.get("lemma") or row.get("certificate")


def profile(path):
    by_key = {}
    for k, bits, name in records(path):
        check(k not in by_key and name is None, (path, k))
        by_key[k] = bits
    return by_key


def literals(name):
    for line in (HERE / (name + ".lean")).read_text(encoding="utf-8").splitlines():
        if line.startswith("  ⟨"):
            check(line.endswith(("⟩,", "⟩]")), line)
            yield ast.literal_eval(line[:-1].replace("⟨", "(").replace("⟩", ")"))


def verify(name, start, ledgers, saved):
    # One expected decision per actual bit, without using extraction's grouping or subtraction.
    expected = {}
    for stage, ledger in ledgers:
        for k, bits, label in records(ledger):
            for x in bits:
                if name == "Transfer" and x not in start.get(k, set()):
                    continue
                check((k,x) not in expected, ("duplicate", k, x))
                expected[k,x] = (stage,label)
    check(expected.keys() == {(k,x) for k, xs in start.items() for x in xs}, name)
    seen = set()
    tally = Counter()
    for (k, m), phases, rest in literals(name):
        check(k not in seen and start[k] == expand(m), (name,k))
        seen.add(k)
        live = start[k].copy()
        for (cuts, after), target in zip(phases, saved, strict=True):
            for (key, mask), label in cuts:
                take = expand(mask)
                check(k == key and take and take <= live, (name,key,mask))
                for x in take:
                    check(expected.pop((key,x)) == label, (key,x,label))
                    tally[label[1]] += 1
                live.difference_update(take)
            check(live == expand(after) == target.get(k, set()), (name,k,after))
        check(not live and not rest, (name,k,rest))
    check(not expected and seen == start.keys(), name)
    check(all(t.keys() <= seen for t in saved), "foreign residual")
    print(name, len(seen), "keys,", tally.total(), "expanded pairs agree")
    return tally


def audit():
    source = BASE / "H39/Round17.csv.gz"
    check(sha256(source.read_bytes()).hexdigest() == PIN, "Round 17 hash")
    initial = profile(source)
    pilot = profile(BASE / "H37/Transfer.csv")
    tally = verify("Transfer", pilot, [("", BASE / "H37/Removals.csv")], [{}])
    check(tally == {"Mixed":2, "Pure":37, "Saturated":11, "Floor132":112}, tally)
    total = 0
    for h in range(35,41):
        folder = BASE / f"H{h}"
        start = {k:v for k,v in initial.items() if k[0] == h}
        if h == 38:
            directories = ["", "active28", "overlap", "spanning"]
            ledgers = [(s, folder / s / "Removed.csv.gz") for s in directories]
            saved = [profile(folder / s / "After.csv.gz") for s in directories]
        else:
            ledgers = [("", folder / ("Removals.csv" if h == 37 else "Removed.csv"))]
            saved = [profile(folder / ("After.csv" if h == 36 else "Residual.csv"))]
            if h == 37:
                saved.insert(0, pilot)
            if h == 39:
                through = profile(folder / "Through125.csv")
                net = profile(folder / "Through126.csv")
                saved = [through, net] + saved
                witness = {(k,x) for k,xs in through.items() for x in xs if 8*k[1]+k[2] == 252}
                host = {(k,x) for k,xs in through.items() for x in xs if 8*k[1]+k[4] >= 254}
                check((len(witness),len(host),len(host & witness)) == (692,1116,414), "H39 overlap")
                check(host - witness == {(k,x) for k,xs in net.items() for x in xs}, "H39 net")
        total += verify(f"H{h}", start, ledgers, saved).total()
    check(len(initial) == 9792 and total == 89777, "all six slices")


if __name__ == "__main__":
    audit()
