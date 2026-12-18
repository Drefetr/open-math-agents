"""Finite upper bounds for contact supply in a completed marked link."""
import subprocess
import tempfile
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from typing import NamedTuple

class Row(NamedTuple):
    bonus: int
    R: tuple
    other: tuple

@lru_cache(None)
def records():
    assert __debug__
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'maxlink'
        subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),'-o',str(path)],check=True)
        raw=subprocess.check_output([str(path)],stderr=subprocess.PIPE)
    out=defaultdict(list)
    out[0,0,0].append(Row(0,(),()))
    for line in raw.splitlines():
        h,k,r,b,*u=map(int,line.split())
        assert len(u)==h
        out[h,k,r].append(Row(b,tuple(u[:r]),tuple(u[r:])))
    assert sum(map(len,out.values()))==11232
    return {k:tuple(v) for k,v in out.items()}

@lru_cache(None)
def bounds(h,k,r):
    """For exact h,k,r return an upper bound tuple or None.
    Values are max aggregate u, max aggregate u to R, max rank bonus,
    max aggregate u + rank bonus, then 12 tail bounds indexed by i=0..11
    for recipients outside R (including all high recipients)."""
    rows=records().get((h,k,r),())
    if not rows: return None
    return tuple(map(max,zip(*[(sum(v.R)+sum(v.other),sum(v.R),v.bonus,sum(v.R)+sum(v.other)+v.bonus,
                  *(sum(max(0,x-i) for x in v.other) for i in range(12))) for v in rows])))

if __name__=='__main__':
    data=records()
    print('h   k   r   patterns   total_u   R_u   rank  total_u+rank')
    for h,k,r in data:
        print(h,k,r,len(data[h,k,r]),*bounds(h,k,r)[:4])
