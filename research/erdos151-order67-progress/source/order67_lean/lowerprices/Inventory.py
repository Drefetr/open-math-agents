"""Noncolourable historical prices. Run from any directory, with assertions.

Default: verify the pinned manifest, prices, source hashes and published logs.
--replay: reconstruct all matrices and recheck the numbers with historical code.
--write: refresh Lean status only, or rebuild the CSV when used with --replay.
Each replay worker has a fresh import path. The historical generators mutate
module globals. Do not import the H32 boundary module in the H30/31 worker.

shared + fallback = the three historical noncolourable logs. Selecting only
shared needs the original order floor, strict density, RankBound and spanning
as in Lower33. It never removes the original requirements on deletion states.
intermediate = Check16 and Check32 witnesses outside that accounting.
e_even and T give inclusive projections of actual cuts, * on a full price.
cut_filter further restricts individual columns. additional_domain includes
graph tests imposed by rows. P counts active bare-fives, W is total d+b.
prerequisite_prices lists upstream steps to retain, not minimal dependencies.
All families concern K4-free original hosts with Cap, no good colouring,
and a completion among existing highs. Graph inputs name the full model,
including rows that may have zero price. The numerical replay proves no
graph row or coverage premise in Lean.
"""
import argparse
import contextlib
import csv
import hashlib
import io
import json
import re
import subprocess
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "Inventory.csv"
O = ROOT / "order67_lower"
L = ROOT / "order67_lower33"
B = L / "Order67Lower32"
E = B / "Order67Excess16"
A = E / "Order67Lower30"
GROUPS = ("early", "middle", "upper", "boundary")
KEEP = {33, 34, 35, *range(39, 51)}
# Numeric manifest at 08d6ae0c445c50623651dec4d40955f84c3c9d5a. The hash
# excludes Lean progress so a status update never changes the data being audited.
PAYLOAD_SHA256 = "f230c6a1dd2db0b5cd4479c49b00b3d254a01b24edd4d558cc57b55b4b302059"
KERNEL = {  # Price ID -> checked fragment only. No graph verdict.
    "26_excess": "excess26_scaled + original26, conditional on contacts",
    "26_e8": "exclude26_e8, direct terminal cut, conditional",
    "26_e30": "exclude_original26, same rates, enlarged cut defect, conditional",
    **{f"{i}_excess": f"excess{i} + early_entry, conditional on contacts" for i in (27,28,29)},
    "27_e8": "exclude27_e8, direct terminal cut, conditional",
    **{str(i): "Selection.negative: sign only, price inequality open" for i in KEEP},
}
COMMON = "fixed-high completion, profiles, incidences, inside, units/tails, raw/clip, private/anchor, reverse, repair/flow, family mass"
CROSS = "active/inactive contacts, dense, Turan, pure12"
LATER = f"{CROSS}, MaxLink, order/density on restrictions, Floor weighted deletion, comparison floors"
BOUNDARY = f"{LATER}, AllHigh32, spanning, cent, recv/rece, active deletion, candidate omissions"
FINAL = f"{BOUNDARY}, inactive selection, insertion, seven spokes, crossing coverage"
INPUTS = ("Order67G11Verify.py Order67G11TwentyFiveVerify.py Order67G11TwentyFourVerify.py "
          "Order67G11NineteenVerify.py Order67G11CoreEight.py Order67G11CoreExcess.py").split()


def rel(p):
    return p.relative_to(ROOT).as_posix()


@lru_cache(None)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


@lru_cache(None)
def sources(group):
    # A superset per replay worker. Hash each path as well as the file bytes.
    base = ROOT if group == "early" else A / "prior"
    files = [base / name for name in INPUTS]
    files += [base / "order67_lower" / name for name in
              ("Order67Lower.py", "Order67LowerFloors.py", "Order67Small29.py")]
    if group == "early":
        files += [O / "LiveDeletion.cpp", O / "NineLoss.py"]
    else:
        files += [A / n for n in ("Verify.py", "AllHigh.py", "All31Light.py",
                  "All31Simple.py", "Floor.cpp", "MaxLink.cpp", "MaxLink.py", "TenPrice.py")]
        if group == "upper":
            files += [L / "UpperFloor.cpp", L / "Upper32.py",
                      base / "order67_lower" / "Order67StrictCut.py"]
        else:
            files += [B / "Check32.py", E / "Check16.py"]
        if group == "boundary":
            files += [L / n for n in ("Boundary.py", "Check33.py", "AllHigh32.py", "Cases.json")]
    return hashlib.sha256("".join(f"{sha(p)}  {rel(p)}\n" for p in sorted(files)).encode()).hexdigest()


def early():
    sys.path.insert(0, str(O))
    import Order67Lower as core
    import Order67Small29 as small
    for h in range(26, 30):
        for name, args in core.cases(h):
            if name.startswith("colour"):
                continue
            key = f"{h}_{name}"
            rows, goal, needs = "", "E=e+m", ""
            if name != "excess":
                rows = ("LiveDeletion mode0 weighted terminal" if args["hi"] <= 28 else
                        "LiveDeletion mode0 plain") if h <= 27 else (
                        "LiveDeletion mode1 weighted" if h == 28 else "LiveDeletion mode2 nine plain")
                rows += ", comparison floors, order/density on restrictions"
                goal, needs = "deletion score", f"{h}_excess"
            yield record(key, core.System(h, **args), O / "Order67Lower.py",
                         O / "prices" / (key + ".json"), rows, goal, needs)
    for name, args in small.cases.items():
        key = "29_small_" + name
        goal = {"debt": "1000D", "max": "1000W", "min": "-1000 pure10+"}.get(name, "deletion score")
        extra, needs = "", "29_excess"
        rows = f"{CROSS}, comparison floors, order/density on restrictions, weighted nine deletion"
        rows += " mode4 strict cut" if name == "E" else " mode3"
        if name in ("A", "B", "C"):
            extra = "W<=1352,pure10+>=15"
            needs += " 29_small_max 29_small_min"
            rows += ", pure-root sum"
        yield record(key, small.system(*args), O / "Order67Small29.py",
                     O / "prices" / (key + ".json"), rows, goal, needs, extra)


def middle():
    sys.path.insert(0, str(B))
    import Check32 as check
    old, v = check.prior, check.prior.V

    def main(key, model, rows="", goal="deletion score", extra="", fallback=False, needs=""):
        if rows:
            needs = f"H{model.H}full" + (" " + needs if needs else "")
        return record(key, model, A / "Verify.py", A / "prices" / (key + ".json"),
                      rows, goal, needs, extra, "fallback" if fallback else "shared")

    for h, ranges in v.CASES.items():
        yield main(f"H{h}full", v.B.System(h, "excess"), goal="E=e+m")
        for lo, hi in ranges:
            rows = LATER
            if h == 31 and lo in (30, 32):
                rows += ", All31Simple"
            elif h == 31 and lo == 38:
                rows += ", All31Light"
            elif hi <= 30 or (h == 31 and hi <= 46):
                rows += ", AllHigh"
            yield main(f"H{h}e{lo}", v.system(h, lo, hi), rows)
    rows = LATER + ", AllHigh"
    for t, end in [(24, 28), (29, 36)]:
        yield main(f"H31e18t{t}", v.system(31, 18, 18, t, end), rows)
    for e, cap, upper, lower, bare in [(14, 20, 1366, 1328, 24), (16, 19, 1362, 1330, 20)]:
        for q, threshold, label in [("D", cap+1, "D"), ("W", upper, "W"),
                                    ("low", -lower, "(-W)"), ("bare", bare, "(2 bare in A)")]:
            key = f"H31e{e}"
            bound = None if q == "D" else cap
            yield main(key + q, v.objective(e, q, threshold, bound), rows, "1000" + label,
                       "" if bound is None else f"D<={cap}", True, "" if bound is None else key + "D")

    # Separate intermediate replays outside the three-log 120. The joint
    # certificate alone handles both e=14 and e=16 after their debt bounds.
    rows += ", spanning, active five, exterior comparisons"
    for name, lo, hi, transform in [("Small", 24, 25, old.small), ("Large", 26, 31, old.large)]:
        yield record(name, transform(old.model(lo, hi)), E / "Check16.py", E / "prices" / (name + ".json"),
                     rows + (", donor1" if lo == 24 else ", legacy"), "weighted" if lo == 24 else "exterior",
                     "H31e16D", "D<=19", "intermediate")
    m = v.system(31, 14, 14, 24, 27)
    m.cols = [(k,s,c) for k,s,c in m.cols if k[0] != "cut" or k[3] <= 20]
    yield record("Exterior14", old.exterior14(m), E / "Check16.py", E / "prices/Exterior14.json",
                 rows + ", legacy", "exterior corollary", "H31e14D", "D<=20, exterior selection surplus corollary", "intermediate")
    for joint in (False, True):
        name = "Prices32" if joint else "Prices14"
        yield record(name, check.system(joint), B / "Check32.py", B / (name + ".json"),
                     rows + ", covering triples, crossing, previousScore", "exterior",
                     "H31e14D H31e16D" if joint else "H31e14D",
                     "T<2e,D<=20" + (",D<=19 if e=16" if joint else ""), "intermediate")


def upper():
    sys.path.insert(0, str(L))
    import Upper32 as u
    for name in u.CASES:
        rows, needs, extra = "", "", ""
        if name != "full":
            rows = LATER.replace("Floor weighted", "UpperFloor strict weighted") + ", lost caps"
            if name != "tail":
                rows += ", first deletion" if name == "first" else ", high roots"
            needs = "full"
            if name == "debt":
                extra = "D-e>=8"
            if name == "small":
                extra, needs = "D-e<=7", "full debt"
                rows += ", legacy, exterior selections, crossing surcharge"
        yield record(name, u.system(name), L / "Upper32.py", L / "UpperPrices.json",
                     rows, "E=e+m" if not needs else "exterior" if name == "small" else "deletion score",
                     needs, extra, selector=name)


def boundary():
    sys.path.insert(0, str(L))
    import Check33 as f
    extra = {"NoFive":"P=0,D>=T", "DebtTen":"P>=1,D-e>=10",
             "FiveCount":"P>=1,8<=D-e<=9", "WidthCap":"P>=1,8<=D-e<=9",
             "LowWidth":"8<=D-e<=9,P>=5,W<=1348", "MidWidth":"8<=D-e<=9,P>=5,W=1350",
             "HighWidth":"8<=D-e<=9,P>=1,1352<=W<=1354"}
    for name, model in f.Boundary.cases():
        needs = "full" if name == "NoFive" else "full NoFive"
        rows = BOUNDARY + (", bonus" if name == "NoFive" else ", weak/donor")
        if name in ("LowWidth", "MidWidth", "HighWidth"):
            needs += " FiveCount WidthCap"
            rows += ", BipWidth, Boost, More"
        yield record(name, model, L / "Boundary.py", L / (name + ".json"), rows,
                     {"WidthCap":"1000W", "FiveCount":"-1000P"}.get(name, "deletion score"),
                     needs, "T<2e," + extra[name])
        del model
    cases = json.loads((L / "Cases.json").read_text())
    f.coverage(cases)
    for i, case in enumerate(cases, 1):
        e, _, _, n, u, mode, level = case
        key = f"{i:02}"
        rows = FINAL + ", " + ("random order" if level == -1 else "top costs") + ", " + mode
        yield record(key, f.system(case), L / "Check33.py", L / "prices" / (key + ".json"),
                     rows, "feasibility", "NoFive DebtTen LowWidth MidWidth HighWidth",
                     f"0<=D-e<=7,{n}<=P<={u},{mode},level={level}",
                     "shared" if i in KEEP else "fallback")


def check_e8(key, cuts):
    """Exact mode-0 terminal losses on all four even excesses, no extrapolation."""
    counts = Counter()
    for t, e, d, loss in cuts:
        q, r = divmod(d, t)
        direct = 12 if q == 0 else 10 + 4*q + 2*int(6*r >= t)
        assert loss == direct, (key, t, e, d, loss, direct)
        counts[e] += 1
    assert counts == ({8:791, 10:1799, 12:3024, 14:2982} if key == "26_e8"
                      else {8:791, 10:1799, 12:2830, 14:2790})


def domain(key, worker, extra, cuts):
    """Recover the actual deletion columns, distinct from graph-side tests.

    In particular debt8 is a row, not a filter on individual cut columns.
    Inclusive even e and T projections are recorded separately.
    """
    if not cuts:
        return ""
    if key in ("26_e8", "27_e8"):
        check_e8(key, cuts)
    top = {"small":7, "FiveCount":9, "WidthCap":9,
           "LowWidth":9, "MidWidth":9, "HighWidth":9}.get(key)
    if key.isdecimal():
        top = 7
    bottom = 10 if key == "DebtTen" else 8 if top == 9 else 0
    strict = worker in ("upper", "boundary") or key in ("Prices14", "Prices32")
    test = "14T<=48e" if worker == "early" else "T<2e" if strict else "760T<=1524e"
    cap = 20 if extra.startswith("D<=20") else 19 if extra.startswith("D<=19") else None

    def expected():
        ts = range(min(c[0] for c in cuts), max(c[0] for c in cuts)+1)
        for e in range(min(c[1] for c in cuts), max(c[1] for c in cuts)+1, 2):
            for t in ts:
                if (14*t > 48*e if worker == "early" else t >= 2*e if strict else 760*t > 1524*e):
                    continue
                lo = max(t, e) if key == "NoFive" else e + bottom
                hi = 5*t
                if top is not None:
                    hi = min(hi, e + top)
                if cap is not None:
                    hi = min(hi, cap)
                if key in ("Prices14", "Prices32"):
                    hi = 20 if e == 14 else 19
                for d in range(lo, hi+1):
                    yield (t, e, d)

    got = {(t, e, d) for t, e, d, _ in cuts}
    assert len(got) == len(cuts) and got == set(expected()), key
    bounds = [test, "e<=D<=5T"]
    if bottom:
        bounds.append(f"D-e>={bottom}")
    if top is not None:
        bounds.append(f"D-e<={top}")
    if cap is not None:
        bounds.append(f"D<={cap}")
    if key == "NoFive":
        bounds.append("D>=T")
    if key in ("Prices14", "Prices32"):
        bounds.append("D<=20 (19 at e=16)")
    return ",".join(bounds)


def record(key, model, gen, path, lemmas, objective, needs, extra="", route="shared", selector=""):
    prices = json.loads(path.read_text())
    if selector:
        prices = prices[selector]
    log = gen.parent / "Replay.txt" if gen.parent != O else O / "verification/complete.log"
    label = {"Exterior14":"Exterior corollary e=14 T=24..27", "Small":"Small T=24..25",
             "Large":"Large T=26..31", "Prices14":"H=31 e=14", "Prices32":"Joint H=31 e=14,16"}.get(key, key)
    if gen.parent == O:
        label += ".json"
    if gen.name == "Check33.py":
        label += " " + " ".join(map(str, json.loads((L / "Cases.json").read_text())[int(key)-1]))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        upper_bound = model.verify(prices)
    line = label + " " + buf.getvalue().strip()
    assert line in log.read_text().splitlines(), line
    assert upper_bound < 0
    nums = list(map(int, re.findall(r"-?\d+", buf.getvalue())))
    n, count, gap, rounding, bound = nums
    assert bound == upper_bound == gap + rounding
    assert n == len(model.cols) and count == len(prices)
    assert len(set(model.keys)) == len(model.keys) and model.eq <= set(model.keys)
    assert all(k in model.keys for k in model.rhs)
    cuts = [v[1:] for v, _, _ in model.cols if v[0] == "cut"]
    assert all(e % 2 == 0 and e <= d <= 5*t for t, e, d, _ in cuts)
    def interval(i):
        if not cuts:
            return "*"
        lo, hi = min(c[i] for c in cuts), max(c[i] for c in cuts)
        return str(lo) if lo == hi else f"{lo}..{hi}"
    case = {"Order67Lower.py":"base", "Order67Small29.py":"small29", "Verify.py":"A30",
            "Upper32.py":"upper", "Boundary.py":"boundary", "Check33.py":"final",
            "Check16.py":"earlier16", "Check32.py":"earlier32"}[gen.name]
    return dict(H=model.H, id=key, route=route, family=case, e_even=interval(1), T=interval(0),
                cut_filter=domain(key, WORKER, extra, cuts), additional_domain=extra, objective=objective, target=model.target, scale=10**8,
                file=rel(path), selector=selector, sha256=sha(path), generator=rel(gen),
                generator_sha256=sha(gen), worker=WORKER, sources_sha256=sources(WORKER),
                log=rel(log), log_sha256=sha(log), log_label=label,
                columns=n, cut_columns=len(cuts), equalities=len(model.eq),
                inequalities=len(model.keys)-len(model.eq), prices=count, gap=gap,
                rounding=rounding, upper=bound, prerequisite_prices=needs,
                graph_inputs=COMMON + (", " + lemmas if lemmas else ""),
                arithmetic="historical integer replay", kernel=KERNEL.get(key,"open"), host="open")


def regenerate():
    for group in GROUPS:
        output = subprocess.check_output([sys.executable, "-B", str(Path(__file__).resolve()),
                                          "--worker", group], text=True)
        yield from json.loads(output)


if __name__ == "__main__" and "--worker" in sys.argv:
    WORKER = sys.argv[2]
    assert WORKER in GROUPS
    with contextlib.redirect_stdout(sys.stderr):
        rows = list(globals()[WORKER]())
    print(json.dumps(rows))
    sys.exit(0)


def cover():
    """Independently enumerate D and P. Case 36 overlaps 33 at T=28."""
    cases = json.loads((L / "Cases.json").read_text())
    assert len(cases) == 50
    all_count, kept_count = Counter(), Counter()
    for e in (14, 16, 18, 20):
        for t in range(24, min(2*e, 36)):
            for d in range(e, e+8):
                for p in range(max(1, t-d), t-(d+4)//5+1):
                    hits = {i:lev for i,(j,b,u,l,h,_,lev) in enumerate(cases, 1)
                            if j == e and b <= t <= u and l <= p <= h}
                    levels = set(hits.values())
                    assert -1 in levels or {0,2,3,5} <= levels
                    all_count[e] += 1
                    if e >= 18 and t >= 27 and (e != 18 or t <= 28 or t >= 32):
                        assert any(i in KEEP and v == -1 for i, v in hits.items())
                        kept_count[e] += 1
    assert sum(all_count.values()) == 5052
    assert kept_count == {18:858, 20:1394}


def check_selection(records):
    """Cross-check the retained Lean source data only. No Lean proof by parsing."""
    text = (HERE / "Selection.lean").read_text()
    # The first 15 H32 bounds occur in historical order in Prices.
    prices_body = text.split("structure Prices ", 1)[1].split("  final :", 1)[0]
    upper = [r["upper"] for r in records if r["family"] in ("upper", "boundary")]
    assert re.findall(r"\((-\d+)\)\s*$", prices_body, re.MULTILINE) == upper, "Selection.Prices drift"
    assert text.count("def cards : List Case := [") == 1
    body = text.split("def cards : List Case := [", 1)[1].split("]", 1)[0]
    by_id = {r["id"]: r for r in records}
    cases = json.loads((L / "Cases.json").read_text())
    expected = []
    for i in sorted(KEEP):
        e, bot, top, n, u, mode, level = cases[i-1]
        assert level == -1
        row = by_id[str(i)]
        prices = json.loads((ROOT / row["file"]).read_text())
        weights = [prices.get(k, 0) for k in ("objective", "previousScore", "allHigh")]
        data = [i, e, bot, top, n, u, "." + mode, *weights, row["gap"], row["rounding"]]
        expected.append("⟨" + ",".join(map(str, data)) + "⟩")
    assert "".join(body.split()) == ",".join(expected), "Selection.cards drift"


def validate(records, write):
    payload = [{k:v for k,v in r.items() if k != "kernel"} for r in records]
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    assert hashlib.sha256(raw).hexdigest() == PAYLOAD_SHA256, "Pinned price manifest changed"
    ids = {r["id"] for r in records}
    assert len(ids) == len(records) == 125 and KERNEL.keys() <= ids
    counts, cols = Counter(), Counter()
    for r in records:
        key, tag = r["id"], r["route"]
        h = int(r["H"])
        needs = set(r["prerequisite_prices"].split())
        assert needs <= ids - {key}
        if tag == "shared":
            assert needs <= {q["id"] for q in records if q["route"] == "shared"}
        if write:
            r["kernel"] = KERNEL.get(key, "open")
        assert r["kernel"] == KERNEL.get(key, "open") and r["host"] == "open"
        assert sha(ROOT / r["file"]) == r["sha256"]
        assert sha(ROOT / r["generator"]) == r["generator_sha256"]
        assert sha(ROOT / r["log"]) == r["log_sha256"]
        assert sources(r["worker"]) == r["sources_sha256"]
        prices = json.loads((ROOT / r["file"]).read_text())
        if r["selector"]:
            prices = prices[r["selector"]]
        assert len(prices) == int(r["prices"])
        assert all(type(v) is int for v in prices.values())
        n, p, g, d, u = (int(r[k]) for k in ("columns", "prices", "gap", "rounding", "upper"))
        assert g + d == u < 0 and d >= 0 and r["scale"] == "100000000"
        assert 0 < p <= int(r["equalities"]) + int(r["inequalities"])
        assert 0 <= int(r["cut_columns"]) < n
        expected = f"{r['log_label']} {n} columns {p} prices gap {g} rounding {d} upper {u}"
        assert expected in (ROOT / r["log"]).read_text().splitlines(), key
        if r["objective"] == "E=e+m":
            # floor division, also for negative corrected numerators
            limit = int(r["target"]) + u // int(r["scale"])
            assert limit == {26:93, 27:94, 28:96, 29:97, 30:99, 31:101, 32:103}[h]
            assert not r["prerequisite_prices"] and not int(r["cut_columns"])
        if r["family"] == "final":
            assert (int(key) in KEEP) == (tag == "shared")
        group = str(h) if h < 32 else r["family"]
        counts[tag, group] += 1
        cols[tag, group] += n
    assert {k:counts["shared", k] for k in ("26","27","28","29","30","31","upper","boundary","final")} == {
        "26":6, "27":6, "28":5, "29":13, "30":6, "31":11, "upper":8, "boundary":7, "final":15}
    assert counts["fallback","31"] == 8 and counts["fallback","final"] == 35
    assert counts["intermediate","31"] == 5
    assert {k:v for (tag,k),v in cols.items() if tag == "shared"} == {
        "26":226738, "27":219884, "28":191841, "29":541635, "30":275183, "31":464158,
        "upper":338574, "boundary":281051, "final":505556}
    assert {r["id"] for r in records if r["route"] == "fallback"} == (
        {f"H31e{e}{suffix}" for e in (14,16) for suffix in ("D", "W", "low", "bare")}
        | {f"{i:02}" for i in range(1,51) if i not in KEEP})
    def total(tag):
        return sum(c for (route, _),c in cols.items() if route == tag)
    assert total("shared") == 3044620 and total("fallback") == 1631337
    cover()
    check_selection(records)
    print("Conditional shortcut: 77 prices / 3044620 columns")
    print("Three logs: 120 prices / 4675957 columns, including 8 more H31 and 35 more final H32")
    print("Separate intermediate replays:", 5, "prices /", total("intermediate"), "columns")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.replay:
        records = [{k: str(v) for k,v in row.items()} for row in regenerate()]
    else:
        with OUT.open(newline="") as stream:
            records = list(csv.DictReader(stream))
    validate(records, args.write)
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(records[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    raw = buf.getvalue().encode()
    if args.write:
        OUT.write_bytes(raw)
    else:
        assert OUT.read_bytes() == raw, "Manifest differs from regenerated data"
    print("Inventory.csv sha256", hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
