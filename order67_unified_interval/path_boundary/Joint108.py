"""Short simultaneous path test. Uses the round-three seeds alone."""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
base = here.parent / "critical_transfer" / "round3"
pc = int.bit_count
prices = {220:5, 221:6, 222:5, 320:6, 321:8, 322:8,
          330:5, 331:7, 332:7, 333:8, 440:5, 441:5, 442:4, 443:4, 444:4}


def rows(data):
    for line in data.splitlines():
        d, *a = map(int, line.split())
        graph = a[:d]
        heavy, _, must, count, *paths = a[d:]
        assert len(paths) == count and not must & ~heavy
        light = ((1 << d) - 1) ^ heavy
        if any(light & ~path for path in paths):
            continue
        large = heavy
        while True:
            if not must & ~large and pc(heavy) + pc(large) <= 22-d:
                nines = heavy ^ large
                cross = nines if d == 8 else light
                labels = tuple((pc(g), pc(g & heavy), pc(g & large))
                               for i, g in enumerate(graph) if cross >> i & 1)
                yield d, pc(nines) + (d == 9), pc(large), labels
            if not large:
                break
            large = (large-1) & heavy


def run(data):
    assert hashlib.sha256(data).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    for k in range(2, 6):
        r, s = (1, 4) if k == 2 else (k*k//3, 3*k)
        assert 1524*(16-8*k+2*r+s)+368*(20-s) < 760*(22-k)+312
        if k == 2:
            assert 1524*6+368*14 < 760*20+312  # R <= 0 and S <= 6
    candidates = list(rows(data))
    cases = [tuple(map(int, r[2:7])) for r in csv.reader((base/'Survivors.csv').open())
             if r[0] == '108']
    assert len(set(cases)) == len(cases) == 9
    print('d8,d9,d10,d11,d12,min8,min9,demand,supply,gap')
    for a,b,c,r,u in cases:
        allowed = {8:set(), 9:set()}
        pool = []
        for d,n,h,labels in candidates:
            if n <= b and h <= c+r+u and (d == 8 or b):
                pairs = {(p,j) for p,j,t in labels}
                allowed[d].update(pairs)
                pool.append((d,h,labels,pairs))
        common = allowed[8] & allowed[9]
        costs = {8:[], 9:[]}
        for d,h,labels,pairs in pool:
            if pairs <= common:
                value = sum(prices.get(100*p+10*j+t, 0) for p,j,t in labels)
                costs[d].append(7*h + (17-2*d)*value)
        x,y = min(costs[8]), min(costs[9]) if b else 0
        demand,supply = a*x+b*y, 7*(10*c+11*r+12*u)
        print(a,b,c,r,u,x,y,demand,supply,demand-supply,sep=',')
        assert demand > supply


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        seeds = Path(sys.argv[1]) if len(sys.argv)>1 else Path(temp)/'seeds'
        if len(sys.argv)==1:
            subprocess.run([sys.executable,'-B',base/'Seeds.py',seeds],check=True,cwd=base)
        run(seeds.read_bytes())
