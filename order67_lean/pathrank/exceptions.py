"""Record historical exceptions for the open coverage proofs. No Lean imports this."""
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TRANSFER = ROOT / "order67_unified_interval/critical_transfer"
TEN = ROOT / "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30"
sys.path.insert(0, str(TEN))
import TenPrice as price


def probes(name, changes):
    # Only add reporting statements, keeping all assertions and search branches.
    text = (TRANSFER / name).read_text(encoding="utf-8")
    for marker, label, fields in changes:
        assert text.count(marker) == 1, marker
        trace = ('{cerr << "' + label + '";for(int n=0;n<9;++n)cerr<<" "<<g[n];'
                 + ''.join('cerr<<" "<<(' + f + ');' for f in fields)
                 + 'cerr<<endl;}')
        if label == "near_adjacent":
            text = text.replace(marker, "if(nearCase(u)){++nearCases;" + trace + "}")
        else:
            text = text.replace(marker, marker + trace)
    with TemporaryDirectory() as d:
        cpp = Path(d) / "report.cpp"
        exe = Path(d) / "report"
        cpp.write_text(text, encoding="utf8")
        subprocess.run(["g++", "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
        r = subprocess.run([str(exe)], check=True, text=True, capture_output=True)
    print(r.stdout.strip(), flush=True)
    fields = {label: names for _, label, names in changes}
    result = []
    for line in r.stderr.splitlines():
        label, *data = line.split()
        if label == "507453" and name == "path18.cpp":
            assert data == ["4567077","15515026","38","216","2"]
            print(line, flush=True)
            continue
        nums = list(map(int, data))
        result.append(dict(kind=label, rows=nums[:9], **dict(zip(fields[label], nums[9:], strict=True))))
    return result


def masks(g):
    return [sum(1 << j for j in n) for n in g]


def local():
    price.L = price.links()
    opposite = price.allroot(price.L[:7], 4)
    end9, ten = [], []
    for g in price.L[7:]:
        n = len(g)
        t = sum(map(len, g)) // 2
        cases = []
        for mask in range(1 << n):
            if n == 10 and mask.bit_count() > 3:
                continue
            m = set(price.bits(mask))
            if any(len(N) > 4 for i, N in enumerate(g) if i not in m):
                continue
            f = 104*t + sum(price.PRICE[len(N)][len(m & N)]
                            for i, N in enumerate(g) if i not in m)
            if f > (2168 if n == 9 else 3848):
                cases.append((mask, m, f))
        for i, N in enumerate(g):
            for j in N:
                if i < j and any(i not in m and j not in m for _, m, _ in cases):
                    if price.impossible(g, i, j):
                        cases = [v for v in cases if i in v[1] or j in v[1]]
        if not cases:
            continue
        if n == 10:
            ten.append(dict(rows=masks(g), triangles=t, mask_score=[[b,f] for b,_,f in cases]))
            continue
        edges, base = price.blocked(g)
        groups = {(i,j): price.pair_blocks(g,edges,base,i,j) for i,j in edges}
        for mask, m, f in cases:
            D = set(base)
            while D:
                old = len(D)
                for i, j in edges:
                    if not {i,j} & m:
                        price.sieve(D,*groups[i,j])
                if len(D) == old:
                    break
            if D:
                rejects = [i for i,N in enumerate(g) if i not in m and len(N) == 4
                           and not price.obstruction(4, set(price.families(g,i,4)), opposite)]
                assert rejects
                end9.append(dict(rows=masks(g), mask=mask, score=f, rejects=rejects))
    assert len(end9) == 4
    print("Post-triangle >3848", [(z['triangles'], len(z['mask_score'])) for z in ten])
    return end9, ten


def generate():
    if not __debug__:
        raise SystemExit("Enable assertions")
    p18 = probes("path18.cpp", [
        ("fail[j>=0]++;", "first_trial", ["i","j"]),
        ("++special;", "switch_pivot", ["i","B1"])])
    assert len(p18) == 38 + 216 + 2
    p19 = probes("round3/Path19.cpp", [
        ("++skipped;", "complete", []),
        ("if(nearCase(u))++nearCases;", "near_adjacent", ["u","A"]),
        ("assert(joinedPair(u));++joinCases;", "joined", ["u","A"]),
        ("assert(nearCase(u));++nearCases;", "near_middle", ["u","targets","A"])])
    assert Counter(x['kind'].split('_')[0] for x in p19) == dict(complete=1, near=12, joined=2)
    nine, ten = local()
    return json.dumps(dict(path18=p18, path19=p19, endpoint9=nine, pair10=ten),
                      separators=(",", ":"), sort_keys=True) + "\n"


if __name__ == "__main__":
    data = generate()
    path = HERE / "exceptions.json"
    if sys.argv[1:] == ["--write"]:
        path.write_text(data, encoding="utf8", newline="\n")
    elif sys.argv[1:] or data != path.read_text(encoding="utf8"):
        raise SystemExit("Unexpected arguments or stale exceptions")
