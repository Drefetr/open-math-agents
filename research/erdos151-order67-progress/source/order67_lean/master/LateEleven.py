"""Generate the compulsory-incidence certificates in LateEleven.lean.

Run in a complete checkout. Supplying the TwoBare.cpp source path is
optional. The generated Lean text is deterministic for this source.
"""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
source = (Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else
          root.parents[1] / "order67_unified_interval/active_contacts/round3/TwoBare.cpp")

def records():
    code = source.read_text()
    assert code.count("++both;") == 1
    code = code.replace("++both;", """++both;
        cerr<<x<<" "<<z<<" ";for(int i=0;i<15;++i)cerr<<h[i]<<" ";cerr<<endl;""")
    with tempfile.TemporaryDirectory() as tmp:
        target = str(Path(tmp)/"pairs")
        subprocess.run(["g++","-O3","-std=c++17","-I",str(source.parent),"-x","c++","-","-o",target],
                       text=True,input=code,check=True)
        res = subprocess.run([target],text=True,capture_output=True,check=True)
        return res.stderr.splitlines()

def positions(m):
    return [i for i in range(15) if m>>i&1]

def tf(r,Q):
    return not any(r[i]>>j&1 and r[i]>>k&1 and r[j]>>k&1 for i,j,k in combinations(Q,3))

def force(x,z,r):
    valid=[Q for Q in combinations(range(15),8) if not(x in Q and 13 in Q or z in Q and 14 in Q)]
    for i in range(15):
        p=[]
        for j in positions(r[i]):
            a=r.copy()
            a[i]^=1<<j
            a[j]^=1<<i
            q=next((sum(1<<k for k in Q) for Q in valid if i in Q and j in Q and tf(a,Q)),None)
            if q:
                p.append((j,q))
        if len(p)>=8:
            return i,sum(1<<j for j,_ in p[:8]),sorted({q for _,q in p[:8]})
    raise ValueError(r)

data=records()
assert len(data)==11
with (root/'LateEleven.lean').open('w') as out:
    print('''import order67_lean.master.LateDose

/-! The eleven upper graphs surviving the four projection tests each
require eight edges at an ordinary position of the common core. -/
namespace Erdos151.Order67.Master.Region14.Quad
''',file=out)
    for n,line in enumerate(data):
        x,z,*r=map(int,line.split())
        for i,j in [(x,13),(z,14)]:
            r[i]|=1<<j
            r[j]|=1<<i
        i,s,w=force(x,z,r)
        print(f'def upper{n} : Matrix := ⟨{x},{z},{r}⟩',file=out)
        print(f'theorem upper{n}_bad : impossible upper{n} :=\n  overload upper{n} {i} {s} {w} (by decide +kernel)\n',file=out)
    print('private def entries : List {r : Matrix // impossible r} := [\n'+',\n'.join(
        f'    ⟨upper{i},upper{i}_bad⟩' for i in range(11))+']',file=out)
    print('''
def survivors := entries.map Subtype.val

theorem overloaded {r : Matrix} (m : r ∈ survivors) : impossible r := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact w.property

end Erdos151.Order67.Master.Region14.Quad''',file=out)
