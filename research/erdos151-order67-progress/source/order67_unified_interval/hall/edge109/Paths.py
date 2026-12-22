"""All round-three prescribed paths at 109 require 24 vertices."""
from collections import Counter
from pathlib import Path
import hashlib
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Enable assertions')
root = Path(__file__).resolve().parents[2]
src = root/'critical_transfer/round3'


def impossible(k, R, S):
    return 1524*(18-8*k+2*R+S)+368*(20-S) < 760*(22-k)+312


def check(data):
    assert hashlib.sha256(data).hexdigest() == '8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    for corner in [(5,8,12),(5,7,15),(4,4,12),(3,3,3),(3,2,6),(3,1,9)]:
        assert impossible(*corner)
    assert impossible(2,-1,6) and impossible(2,0,3)
    reasons,keep = Counter(), Counter()
    for line in data.splitlines():
        d,*row = map(int,line.split())
        g = row[:d]
        heavy,_,must,n,*paths = row[d:]
        assert n == len(paths)
        light = ((1<<d)-1)^heavy
        if any((light & ~p).bit_count()>=2 for p in paths):
            reasons['two lights']+=1
            continue
        for p in paths:
            if light & ~p:
                x = (light & ~p).bit_length()-1
                must |= g[x] & ~p
        if must & light or must.bit_count()+heavy.bit_count()>22-d:
            reasons['large positions']+=1
            continue
        for p in paths:
            if light & ~p:
                x = (light & ~p).bit_length()-1
                S = 3+(g[x]&p).bit_count()-(heavy&p).bit_count()-(must&p).bit_count()
                if impossible(2,9-d,S):
                    break
        else:
            assert all(not (light & ~p) for p in paths)
            assert d!=8 or not paths or not light
            keep[d,bool(paths)] += 1
            continue
        reasons['boundary']+=1
    print(reasons,keep)
    assert sum(keep.values())==470 and sum(reasons.values())==6121


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(td)/'seeds'
        if len(sys.argv)==1:
            subprocess.run([sys.executable,'-B',src/'Seeds.py',file],cwd=src,check=True)
        check(file.read_bytes())
