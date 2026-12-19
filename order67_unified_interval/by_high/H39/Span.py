"""Replay the order-28 discharging proof with exact integers."""
import hashlib
import itertools
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
here = Path(__file__).resolve().parent
base = next(p for p in here.parents if p.name == "order67_unified_interval")
sys.path.insert(0, str(base / "critical_transfer/round5"))
from Exterior import ZMAX, ceiling


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def caps():
    for d, bound in zip(range(8, 14), (17,17,17,16,8,0)):
        best = -1
        for D in itertools.combinations_with_replacement(range(8, 14), d):
            s = sum(D) - 8*d
            floor = min(max(q,2*q-ceiling(d,z,D,True))
                        for z in range(ZMAX[d]+1) for q in [39-z])
            if 5*d-s < floor:
                continue
            best = max(best, s)
            if d == 11 and 13 not in D:
                assert s + D.count(11) + 2*D.count(12) <= 16
        assert best == bound
        print(d, "exterior cap", best)


def verify(path):
    assert digest(path) == "00f329a0feba81e85b4d5cdafaf2a51b69eb5ebfd0e6c48681dfbd0e9f470670"
    price = {0:0}
    for line in (here/"SpanPrice.txt").read_text().splitlines():
        h,v = map(int,line.split())
        assert h not in price
        price[h] = v
    seen = set()
    best = {}
    for line in path.read_text().splitlines():
        d,*labels,total = map(int,line.split())
        key = (d,*labels)
        assert 8 <= d <= 9 and len(labels) == 10 and key not in seen
        seen.add(key)
        score = total + (2*d-17)*sum(price[x] for x in labels)
        assert score > 0
        best[d] = min(best.get(d,score),score)
    assert len(seen) == 26182
    print("Small-root signatures",len(seen),"minimum scores",best)


def run(b):
    def compile_source(src,exe):
        subprocess.run(["g++","-std=c++17","-O3","-march=native","-I",str(src.parent),str(src),"-o",str(exe)],check=True)

    if len(sys.argv) == 2:
        inputs = Path(sys.argv[1]).resolve()
    else:
        inputs = b
        src = base.parent / "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenLinks.cpp"
        (b/"all.cpp").write_text(src.read_text().replace("n<=10","n<=12"))
        subprocess.run(["g++","-std=c++17","-O3","-march=native","-I",str(src.parent),str(b/"all.cpp"),"-o",str(b/"all")],check=True)
        with (b/"catalogue").open("w") as out:
            subprocess.run([b/"all"],stdout=out,check=True)
        subprocess.run([sys.executable,"-B",base/"critical_transfer/round3/Seeds.py",b/"seeds"],check=True)
    seeds, catalogue = inputs/"seeds", inputs/"catalogue"
    assert digest(seeds) == "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
    assert digest(catalogue) == "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c"
    for d in range(10,13):
        with catalogue.open() as src, (b/f"c{d}").open("w") as out:
            out.writelines(row for row in src if len(row.split()) == d)
    compile_source(here/"SpanLarge.cpp",b/"large")
    subprocess.run([b/"large"],cwd=b,check=True)
    compile_source(here/"SpanSmall.cpp",b/"small")
    with (b/"records").open("w") as out:
        subprocess.run([b/"small",seeds,"123","3"],stdout=out,check=True)
    verify(b/"records")


if __name__ == "__main__":
    caps()
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
