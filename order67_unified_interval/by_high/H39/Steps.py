"""Integer certificates for the two order-28 edge counts. See replay.sh."""
import subprocess
import sys
import tempfile
from pathlib import Path
import Span

if not __debug__:
    raise RuntimeError("Assertions required")
here = Path(__file__).resolve().parent
expected = {
    124: {
        "Small": [(8,1040400,644038,-74736),(9,25385540,4669229,-20)],
        "Large": [(10,882,739200,0,-23614),(11,14002,18925696,0,-11817),
                  (12,278316,504421885,0,-35408)],
    },
    125: {
        "Small": [(8,1040400,518273,-38),(9,25385540,3011338,-35)],
        "Large": [(10,882,738592,0,-37),(11,14002,18919616,0,-20),
                  (12,278316,504354165,0,-24)],
    },
}


def prices(path, m):
    coeff = {}
    for line in path.read_text().splitlines():
        a,b,h,r,value = map(int,line.split())
        key = a,b,h,r
        assert key not in coeff and abs(value) < 10**12
        assert 0 <= h < (1<<19)
        coeff[key] = value
        if (a,b,r) == (0,1,0):
            continue  # signed eight-nine matching
        if m == 125 and a == 0 and 2 <= b <= 4 and h in (1,2) and r == 0:
            continue  # signed codegree and light codegree
        assert value >= 0
        assert (key in {(-1,0,0,0),(-2,0,0,0),(-3,0,0,1)}
                or (a,b,r) == (1,0,1)
                or (a in (0,1) and 2 <= b <= 4 and h == 0 and r in (0,1))
                or (m == 125 and (a,b,r) == (1,1,1))
                or (m == 125 and (a,h,r) == (0,3,1) and 2 <= b <= 4))
    A,B,C = (coeff[z,0,0,int(z==-3)] for z in (-1,-2,-3))
    lower = 28*A-(2*m-224)*B+6*(m-124)*C
    assert lower == {124:424192,125:2798926}[m] and B >= 0 and C >= 0
    print(m,"prices",len(coeff),"aggregate lower bound",lower,flush=True)


def replay(inputs, m, build):
    seeds, catalogue = inputs/"seeds", inputs/"catalogue"
    assert Span.digest(seeds) == "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a"
    assert Span.digest(catalogue) == "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c"
    path = here/f"Step{m}Price.txt"
    prices(path,m)
    for mode,src in [("Small",seeds),("Large",catalogue)]:
        subprocess.run(["g++","-std=c++17","-O3","-march=native",f"-DWITNESS={m}",
                        here/f"Step{mode}.cpp","-o",build/mode],check=True)
        result = subprocess.check_output([build/mode,src,path],text=True)
        records = [tuple(map(int,line.split())) for line in result.splitlines()]
        print(mode,records,flush=True)
        assert records == expected[m][mode]
        assert all(r[-1] < 0 for r in records)


if __name__ == "__main__":
    assert len(sys.argv) == 3 and int(sys.argv[2]) in expected
    Span.caps()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(sys.argv[1]).resolve(),int(sys.argv[2]),Path(tmp))
