"""Replay all admissible deletions starting at the 48 maximal rows."""
from ast import literal_eval
from pathlib import Path
from re import findall

root = Path(__file__).resolve().parent
graphs = [tuple(literal_eval(x)) for x in findall(r"def graph\d+ : Rows := (.*)",(root / "LateCap.lean").read_text())]

def sub(s,t):
    return all(not (i &~j) for i,j in zip(s,t))

def tri(r,m):
    return any(r[i]&m&r[j] for i in range(14) if m>>i&1 for j in range(i) if (r[i]&m)>>j&1)

def drop(r,i,j):
    s=list(r)
    s[i]&=~(1<<j)
    s[j]&=~(1<<i)
    return tuple(s)

eights = [m for m in range(1<<14) if m.bit_count()==8]

def down(r,edges):
    assert r in graphs
    if not edges:
        return '.endAt '+str(graphs.index(r))
    (i,j),*ee=edges
    s=drop(r,i,j)
    if s in graphs:
        return '.branch ('+down(r,ee)+') ('+down(s,ee)+')'
    q=next(q for q in eights if q>>i&1 and q>>j&1 and not tri(s,q))
    return '.pin '+str(q)+' ('+down(r,ee)+')'

uppers=[r for r in graphs if all(r==s or not sub(r,s) for s in graphs)]
assert len(uppers)==48
with (root/'LateMax.lean').open('w') as out:
    print('''import order67_lean.master.LateDown

/-! Admissible spanning subgraphs of the 48 upper matrices. -/
namespace Erdos151.Order67.Master.Region14

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
''',file=out)
    for r in uppers:
        e=[(i,j) for i in range(14) for j in range(i) if r[i]>>j&1]
        later=[(i,j) for i,j in e if drop(r,i,j) in graphs]
        B=sum(1<<(14*i+j) for i,j in later)
        k=graphs.index(r)
        proof=down(r,[x for x in e if x not in later]+later)
        print('theorem graph%d_complete : Complete graph%d :=\n  down graph%d %d (%s) (by decide +kernel)\n'%(k,k,k,B,proof),file=out)
    print('private def verified : List {r : Rows // Complete r} := [\n'+',\n'.join('    ⟨graph%d,graph%d_complete⟩'%(graphs.index(r),graphs.index(r)) for r in uppers)+']',file=out)
    print('''
def upperMatrices := verified.map Subtype.val

theorem upper_complete {r : Rows} (m : r ∈ upperMatrices) : Complete r := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact w.property

end Erdos151.Order67.Master.Region14''',file=out)
