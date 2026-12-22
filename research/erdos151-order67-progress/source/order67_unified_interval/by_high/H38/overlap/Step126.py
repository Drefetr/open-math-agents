"""Integer verification of the H38 individual witness floor at order 28."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

here = Path(__file__).resolve().parent
price = here / "Step126Price.txt"


def verify():
    terms = {}
    for line in price.read_text().splitlines():
        a,b,k,r,value = map(int,line.split())
        key = (a,b,k,r)
        assert key not in terms and abs(value) < 10**10
        terms[key] = value
        if (a,b,r) == (0,1,0):
            assert 0 <= k < 1<<19
            continue
        if a == -4 and 2 <= b <= 4 and k in (0,1) and r == 0:
            continue
        assert value >= 0
        assert (key in {(-1,0,0,0),(-2,0,0,1),(-3,0,0,1)}
                or (a in (6,8) and 0 <= b < 1<<19 and k == 0 and r == 1)
                or (a in (0,1) and 2 <= b <= 4 and k in (0,1) and r == 1)
                or (a == -4 and 2 <= b <= 4 and k in (2,3) and r == 1))
    A,B,C = (terms[-i,0,0,int(i>1)] for i in (1,2,3))
    lower = 28*A - 28*B + 6*C
    assert lower == 32934
    print("H38 Step126 terms, aggregate minimum",len(terms),lower,flush=True)


def inputs(tmp):
    if len(sys.argv) == 2:
        return Path(sys.argv[1]).resolve()
    assert len(sys.argv) == 1
    root = here.parents[2]
    src = root.parent / "order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenLinks.cpp"
    (tmp/"all.cpp").write_text(src.read_text().replace("n<=10","n<=12"))
    subprocess.run(["g++","-std=c++17","-O3","-I",src.parent,tmp/"all.cpp","-o",tmp/"all"],check=True)
    with (tmp/"catalogue").open("w") as out:
        subprocess.run([tmp/"all"],stdout=out,check=True)
    subprocess.run([sys.executable,"-B",root/"critical_transfer/round3/Seeds.py",tmp/"seeds"],check=True)
    return tmp


expected = {
    "Small": [(8,1040400,493445,-101),(9,25385540,2610849,-98)],
    "Large": [(10,882,732327,0,-83),(11,14002,18847722,0,-96),
              (12,278316,503440487,0,-97)]
}


def replay(tmp):
    seeds = inputs(tmp)
    for mode,file,digest in [
        ("Small","seeds","8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"),
        ("Large","catalogue","e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c")
    ]:
        assert sha256((seeds/file).read_bytes()).hexdigest() == digest
        subprocess.run(["g++","-std=c++17","-O3","-march=native",here/f"Step126{mode}.cpp",
                        "-o",tmp/mode],check=True)
        rows = subprocess.check_output([tmp/mode,seeds/file,price],text=True)
        actual = [tuple(map(int,line.split())) for line in rows.splitlines()]
        print(mode,actual,flush=True)
        assert actual == expected[mode] and all(r[-1] < 0 for r in actual)


if __name__ == "__main__":
    verify()
    with TemporaryDirectory() as work:
        replay(Path(work))
