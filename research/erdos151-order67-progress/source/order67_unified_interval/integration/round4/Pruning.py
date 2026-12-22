"""Exhibit the unsafe historical bound and replay an exhaustive replacement."""
from itertools import combinations_with_replacement as lists
from pathlib import Path
import subprocess, tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parents[2]
# k ordered pair costs remaining, first a, later candidate c.
bad=[]
for k in range(2,9):
    for seq in lists(range(1,9),k):
        a=seq[0]
        for c in seq[1:]:
            assert (k-1)*a+c<=sum(seq)
            if a+(k-1)*c>sum(seq):
                bad.append(seq)
                break
assert bad[0]==(1,1,2)
print('first counterexample to later-pair rule',bad[0],'budget',sum(bad[0]),flush=True)

src=(root/'inactive_recurrence/round3/RestoreExtra.cpp').read_text()
old='(k3?0:k2-1)*groups[2][j].cost<=left-a.cost'
assert src.count(old)==1
# Use a different implementation from the specialist. Remove this bound
# altogether and compare success/failure, ignoring intermediate visit counts.
code=src.replace(old,'true')
with tempfile.TemporaryDirectory() as t:
    d=Path(t)
    (d/'checked.cpp').write_text(code)
    subprocess.run(['g++','-std=c++17','-O3','-march=native',d/'checked.cpp','-o',d/'check'],check=True)
    result=subprocess.check_output([d/'check'],text=True).splitlines()
expected=(root/'hall/edge110/round4/four_bare/Corrected.txt').read_text().splitlines()
assert len(result)==len(expected)==12
for a,b in zip(result,expected):
    prefix,x=a.split(' visits ')
    reference,y=b.split(' visits ')
    assert prefix==reference
    counts=list(map(int,x.split()))
    assert all(p>=q for p,q in zip(counts,map(int,y.split()),strict=True))
    assert not counts[-1]
    print(a)
