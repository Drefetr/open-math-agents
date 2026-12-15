"""Regenerate the triangle-free 8- and 9-link checks for the excess argument."""
import argparse
from itertools import combinations
from collections import Counter
from pathlib import Path

def encode(p):
    return sum(x << (4*i) for i,x in enumerate(p))

def tree(m):
    pairs=[(i,j) for j in range(m) for i in range(j)]
    E={(x,y):1<<n for n,(i,j) in enumerate(pairs) for x,y in ((i,j),(j,i))}
    full=(1<<len(pairs))-1
    triples=[(sum(E[e] for e in combinations(t,2)),t) for t in combinations(range(m),3)]
    cuts=[(sum(E[i,j] for i,j in pairs if ((s>>i)^(s>>j))&1==0),s)
          for s in range(1<<(m-1))]
    def improve(yes,no,p,rem):
        k=len(p)
        for i in rem:
            for j,v in enumerate(p):
                if E[j,k]&no:
                    if E[v,i]&yes:
                        return p+[i]+[x for x in rem if x!=i]
                elif not E[v,i]&yes:
                    break
            else:
                a=improve(yes,no,p+[i],[x for x in rem if x!=i])
                if a:return a
    def solve(yes=0,no=0,d=0):
        for t,(i,j,k) in triples:
            if t&yes==t:return f"(.triangle {i} {j} {k})"
        p=improve(yes,no,[],list(range(m)))
        if p:return f"(.reject {encode(p)} {encode([p.index(i) for i in range(m)])})"
        if d>=len(pairs)-10:
            for f,s in cuts:
                r=f&~no
                if r.bit_count()<=1:
                    i,j=pairs[max(0,r.bit_length()-1)]
                    return f"(.near {s} {i} {j})"
        if d==len(pairs):
            deg=[sum(bool(yes&E[i,j]) for j in range(m) if i!=j) for i in range(m)]
            if min(deg)<2:return f"(.tiny {deg.index(min(deg))})"
            assert checker(m,E,yes,deg)
            return ".profile"
        return d,solve(yes|1<<d,no,d+1),solve(yes,no|1<<d,d+1)
    return pairs,solve()

def checker(m,E,y,d):
    B={i for i,x in enumerate(d) if x==4}
    def adj(i,j):return bool(E.get((i,j),0)&y)
    v=range(m)
    if m==8:
        assert sum(d)<=24 and max(d)<=4 and len(B) in (0,2)
        if not B and 2 in d:assert sum(d)<=22
        for i,j in combinations(v,2):
            c=[z for z in v if adj(i,z) and adj(j,z)]
            if B=={i,j}:assert not adj(i,j) and len(c)==2 and all(d[t]==2 for t in c)
            elif sum(d[t]==2 for t in c)>=2:raise AssertionError
    else:
        for i in v:
            if all(j==i or d[j]<=3 for j in v):
                assert sum(d)<27 or (d[i]==4 and sum(d)==28)
        if max(d)<=4 and sum(d)>=27:
            for s in range(512):
                C={i for i in v if s>>i&1}
                if not B<=C:continue
                if not all(sum(adj(i,j) for j in C)>=2 for i in B):continue
                if not all(sum(adj(i,j) for j in B)<=1 for i in C-B):continue
                Z={i for i in C-B if any(adj(i,j) for j in B)}
                assert sum(d)<27+len(Z)
    return True


def render():
    blocks=[]
    for m in [8,9]:
        pairs,root=tree(m)
        def literal(t):
            if isinstance(t,str):return t
            k,a,b=t
            i,j=pairs[k]
            return f"(.fork {i} {j}\n "+literal(a)+"\n "+literal(b)+")"
        def emit(t,y,n):
            term=literal(t)
            if term.count(".fork")>500 or term.count(".profile")>6:
                k,a,b=t
                i,j=pairs[k]
                edge=(1<<(9*i+j))|(1<<(9*j+i))
                p,q=emit(a,y|edge,n),emit(b,y,n|edge)
                term=f".fork {i} {j} block{p} block{q}"
                proof=f"compose (i := {i}) (j := {j}) (y := {y}) (n := {n}) ok{p} ok{q}"
            else:
                proof="by decide +kernel"
            index=len(blocks)
            blocks.append(f"def block{index} : Tree {m} :=\n  {term}\n"
                          f"theorem ok{index} : valid {y} {n} block{index} = true := {proof}\n")
            return index
        top=emit(root,0,0)
        print(m,literal(root).count(".fork"),"splits",literal(root).count(".profile"),"profiles")
        blocks.append(f"def plan{m} := block{top}\n"
                      f"theorem checked{m} : valid 0 0 plan{m} = true := ok{top}\n"
                      f"#print axioms checked{m}\n")
    return """import Order67G11CoreExcessCheck

/-! Generated link trees, verified by kernel reduction. -/
namespace Erdos151.Order67.G11Core.Excess
set_option maxHeartbeats 0
set_option maxRecDepth 100000

"""+'\n'.join(blocks)+"end Erdos151.Order67.G11Core.Excess\n"


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    if not __debug__:ap.error("verification uses assertions")
    s=render()
    path=Path(__file__).with_name("Order67G11CoreExcessData.lean")
    if args.write:path.write_text(s,encoding="utf8",newline="\n")
    if s!=path.read_text(encoding="utf-8-sig"):raise ValueError("link tree mismatch")
