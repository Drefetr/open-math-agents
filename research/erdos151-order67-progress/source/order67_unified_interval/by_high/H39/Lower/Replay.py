"""Replay the 126-edge certificate on the H39 hypotheses and audit both link ranges."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Assertions required")

here = Path(__file__).resolve().parent
transfer = here.parents[1] / "H38" / "overlap"
price = transfer / "Step126Price.txt"
light = here.parent / "Light"


def check_prices():
    assert hashlib.sha256(price.read_bytes()).hexdigest() == (
        "6d7851d1d79d110c2f07a5a77db9a816b6641ae4aab38ffa701f7b443878a414")
    constants = {(-1,0,0,0):993871, (-2,0,0,1):1000000, (-3,0,0,1):34091}
    table = {}
    for line in price.read_text().splitlines():
        a,b,h,r,v = map(int,line.split())
        key = a,b,h,r
        assert key not in table and abs(v) <= 10**6
        table[key] = v
        if key in constants:
            continue
        if (a,b,r) == (0,1,0):  # signed matching
            assert 0 <= h < 2**19
        elif a in (6,8):
            assert 0 <= b < 2**19 and (h,r) == (0,1) and v >= 0
        elif a == -4:
            assert 2 <= b <= 4
            assert (h in (0,1) and r == 0) or (h in (2,3) and r == 1 and v >= 0)
        else:
            assert a in (0,1) and 2 <= b <= 4 and h in (0,1) and r == 1 and v >= 0
    assert len(table) == 105 and constants.items() <= table.items()
    A,B,C = (table[k] for k in constants)
    assert 28*A - (2*126 - 8*28)*B + 6*C == 32934


def replay(cache):
    check_prices()
    # The imported verifier checks both input hashes and the exact maxima.
    subprocess.run([sys.executable, "-B", transfer/"Step126.py", cache], check=True)
    subprocess.run([sys.executable, "-B", light/"Stars.py"], cwd=light, check=True)
    with tempfile.TemporaryDirectory() as folder:
        for checker, data in [("Small", "seeds"), ("Large", "catalogue")]:
            program = Path(folder)/checker
            subprocess.run(["g++", "-O3", "-march=native", "-std=c++17",
                            here/(checker+".cpp"), "-o", program], check=True)
            output = subprocess.check_output([program, cache/data, price], text=True)
            print("Independent H39", checker, "audit", flush=True)
            print(output, end="", flush=True)
            if checker == "Small":
                assert [tuple(map(int,row.split())) for row in output.splitlines()] == [
                    (8,1040400,464499,51293,-2), (9,25385540,1076819,1290,-2)]
    print("H39 individual order-28 edge floor 127 verified", flush=True)


if __name__ == "__main__":
    assert len(sys.argv)==2
    replay(Path(sys.argv[1]).resolve())
