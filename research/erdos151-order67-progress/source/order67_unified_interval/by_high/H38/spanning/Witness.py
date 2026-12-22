"""Check both 128 and 129 at order 29 by a common 129-edge budget."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'overlap'))
import Step126


def prices():
    p = {}
    for line in (here/'Price.txt').read_text().splitlines():
        a,b,k,r,v = map(int,line.split())
        key = (a,b,k,r)
        assert key not in p and abs(v)<10**7
        p[key] = v
        if a == -4:
            assert b in (2,3,4) and k in (0,1) and r==0
        elif (a,b)==(0,1):
            assert 0<=k<2**19 and r==0
        else:
            assert v>=0
            assert (key in [(-1,0,0,0),(-2,0,0,1),(-3,0,0,1)]
                    or (a==6 and 0<=b<2**19 and (k,r)==(0,1))
                    or (a in (0,1) and b in (2,3,4) and k in (0,1) and r==1))
    A,B,C = p[-1,0,0,0],p[-2,0,0,1],p[-3,0,0,1]
    assert len(p)==83 and (A,B,C)==(898000,1000000,13345)
    lower = 29*A-26*B
    assert lower==42000
    # Order twelve link. Give every possible supply. With p the codegree,
    # the light neighbour terms linear in p cancel against C.
    assert p[-4,4,0,0]==-C and (-4,4,1,0) not in p
    light,nine = (sum(p.get((a,4,k,1),0) for k in (0,1)) for a in (0,1))
    upper = A-4*B-36*C+12*max(light,nine+5*C,8*C)
    assert upper==-38292
    print("aggregate lower",lower,"degree 12 upper",upper,flush=True)


def replay(cache,tmp):
    assert sha256((cache/'seeds').read_bytes()).hexdigest()=='8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    assert sha256((cache/'catalogue').read_bytes()).hexdigest()=='e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c'
    prices()
    subprocess.run([sys.executable,'-B',here/'Path129.py',cache/'seeds'],check=True)
    for mode,source,expected in (
        ('Small','seeds',[(8,654305,529,-27),(9,11343364,28,-8)]),
        ('Large','catalogue',[(10,882,739200,0,-60),(11,14002,18925696,0,-29)])
    ):
        exe = tmp/mode
        subprocess.run(['g++','-std=c++17','-O3','-march=native',here/(mode+'.cpp'),'-o',exe],check=True)
        output = subprocess.check_output([exe,cache/source,here/'Price.txt'],text=True)
        actual = [tuple(map(int,line.split())) for line in output.splitlines()]
        print(mode,actual,flush=True)
        assert actual==expected and all(row[-1]<0 for row in actual)


if __name__ == '__main__':
    assert len(sys.argv)<=2
    with TemporaryDirectory() as tmp:
        replay(Step126.inputs(Path(tmp)),Path(tmp))
