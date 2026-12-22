"""Run with python3 -B replay.py. Add --generate only to rediscover prices."""
import hashlib, sys, csv, subprocess, tempfile
from fractions import Fraction
from collections import Counter
from pathlib import Path
from build import R,s
sys.path.insert(0,str(R))
import Population as P
here=Path(__file__).resolve().parent
generate='--generate' in sys.argv

def solve(M,pop,C):
    from scipy.optimize import linprog
    cols=[([int(i==d) for i in range(5)]+[near[b]*(d==a)-near[a]*(d==b) for a,b in P.labels],-p,t) for d,Rd in enumerate(C) for near,p,t in Rd]
    A,B,c=zip(*cols)
    rhs=list(pop)+[0]*10
    res=linprog(c,A_ub=[B],b_ub=[0],A_eq=list(zip(*A)),b_eq=rhs)
    budget=1524*(2*M-200)-760*25-312
    if res.success and res.fun<=budget+1e-6:
        return 'open',[f'{i}@{Fraction(float(x)).limit_denominator(1000000)}' for i,x in enumerate(res.x) if x>1e-8]
    if res.success:
        price=[*res.eqlin.marginals[5:],-res.ineqlin.marginals[0]]
    else:
        dual=linprog([0]*16,A_ub=[a+[-b] for a,b in zip(A,B)]+[[-v for v in rhs]+[0]],b_ub=[*c,-budget-1],bounds=[(None,None)]*15+[(0,None)])
        assert dual.success
        price=dual.x[5:]
    return 'price',list(map(str,[10**7]+[round(x*10**7) for x in price]))

def audit():
    file=here/'Certificates.csv'
    inp=list(csv.reader((R/'Survivors.csv').open()))
    data=[inp[0]+['status','proof']]
    counts=Counter()
    old=None if generate else iter(list(csv.reader(file.open()))[1:])
    for row in inp[1:]:
        M,E,*pop=map(int,row)
        if M>110:continue
        assert E==2*M-200
        C=P.allcols(M,tuple(pop))
        if generate:
            status,proof=solve(M,pop,C)
        else:
            rec=next(old)
            assert rec[:7]==row
            status,proof=rec[7],rec[8].split()
        assert status in ('price','open')
        P.check(M,tuple(pop),C,status,proof)
        counts[M,status]+=1
        data.append(row+[status,' '.join(proof)])
    print(counts)
    assert len(data)==140
    if generate:
        with file.open('w',newline='') as out:csv.writer(out,lineterminator='\n').writerows(data)
    else:assert next(old,None) is None

with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'test.cpp').write_text(s)
    def run(*args):subprocess.run(args,check=True,cwd=R)
    if '--seeds' in sys.argv:
        (d/'seeds').write_bytes(Path(sys.argv[sys.argv.index('--seeds')+1]).read_bytes())
    else:
        run(sys.executable,'-B',R/'Seeds.py',d/'seeds')
    assert hashlib.sha256((d/'seeds').read_bytes()).hexdigest()=='8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    assert len((d/'seeds').read_text().splitlines())==6591
    run('g++','-std=c++17','-O3',d/'test.cpp','-o',d/'test')
    run(d/'test',d/'seeds',d/'stats',d/'cols')
    P.read(d/'cols')
    audit()
    print((d/'stats').read_text())
