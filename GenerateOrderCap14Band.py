"""Generate and replay the shared cap-14 terminal-order certificates."""
import argparse
from pathlib import Path
from functools import cache

from GenerateOrder85High26 import OPTIONS, cases, dispatch
from GenerateOrder85AllCounts import prices as prior
from GenerateOrder85High19 import feasible
from GeneralComparisonProbe import SEEDS, allowance
@cache
def child(m): return SEEDS[13][m] if m<=67 else [354,368,382,398,415,432,449,468,486][min(m-68,8)]
P = {84-k:(a,u,t,v,rho) for k,_,_,(a,u),(t,v),rho,_ in prior() if k<=30}
@cache
def baseline(m):
    best=max(((m*u+m-2*a-1)//(m-2*a),a,u)
      for a in range(-15,(m+1)//2)
      for u in [min(d*d+child(m-1-d)-a*d for d in range(15))])
    return best

ORDERS = range(85,98)
TERMINALS = range(51,97)
EXPECTED = [116,1052,1976,3064,4072,5004,5872,6816,7764,8916,9922,10918,11833]


def contact(n):
    return (n+1)*(n-27)


def root(n,m):
    return n-1-m


def gap_count(n,m):
    return max(0,contact(n)//18+1-(18+8*root(n,m)))


def table(m, weights):
    lam,mu,rho = weights
    k = 96-m
    out = []
    for j in range(k+1):
        top = 381-(18+8*k)+14*(k-j)
        if j == 0:
            out.append([lam*(28-2*min(5,g//27)) for g in range(top+1)])
            continue
        prev = out[-1]
        row = []
        for g in range(top+1):
            candidates = []
            for s in range(min(5,g//(27+j))+1):
                lo = 27+j
                hi = min(m+1+j,g//s) if s else m+1+j
                pivot = g//(s+1)
                hs = [h for h in (lo,hi,pivot,pivot+1) if lo<=h<=hi]
                # The first feasible excess is cheapest for every allowed charge.
                e = 0
                if rho:
                    e = next((e for e in range(7-s) if any(
                        h*e+max(0,5-s-e)*min(h,g-h*s)>=18+8*j for h in hs)),None)
                if e is None:
                    continue
                candidates.extend(lam*(40-4*s)-mu*w+rho*e+prev[g+14-2*s-w]
                                  for w in range(e,7-s))
            row.append(min(candidates,default=60000))
        assert max(row)<262144 and all(a>=b for a,b in zip(row,row[1:]))
        out.append(row)
    return out


def exact_prices(m):
    a,u,t,v,rho = P[m]
    lam,mu = m-2*a,4*(t-a)
    assert 0<=mu<=lam and 4*(v-u)+10*mu>=0
    assert all(s*d+b<=d*d+child(m-1-d) for s,b in [(a,u),(t,v)] for d in range(15))
    return (a,u,t,v,rho),(lam,mu,rho)


def emit_rows(m, weights, rows):
    lam,mu,rho = weights
    packed = [f"({len(row)}, {sum(x << (18*i) for i,x in enumerate(row))})" for row in rows]
    text = ["private def values : Nat → Prod Nat Nat",
            *[f"  | {j} => {entry}" for j,entry in enumerate(packed)], "  | _ => (0, 0)", ""]
    for j,row in enumerate(rows):
        blocks = (len(row)+15)//16
        disjunction,patterns = cases(blocks)
        text += OPTIONS + [f"private theorem row{j} : Cap14Band.verifyRow values {m} {lam} {mu} {rho} {j} = true := by",
                           f"  apply Cap14Band.verifyRow_of_slices (b := {blocks}) rfl (by decide)",
                           "  intro i hi",
                           f"  rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", ""]
    text += [f"def potential : Potential {m} {lam} {mu} {rho} where", "  rows := values",
             "  checked := by", "    intro j hj", f"    change j ≤ {96-m} at hj"]
    branches = dispatch(0,96-m,"    ")
    for pos in range(len(branches)-2,-1,-1):
        if branches[pos].endswith("· "):
            branches[pos] += branches.pop(pos+1).lstrip()
    return text + branches + [""]


def module(m, tables):
    floor,a0,u0 = baseline(m)
    assert 2*a0<m and (m-2*a0)*(floor-1)<m*u0
    assert all(a0*d+u0<=d*d+child(m-1-d) for d in range(15))
    priced = m in tables
    data,weights = exact_prices(m) if priced else ((0,0,0,0,0),None)
    text = ["import OrderCap14BandNumerics", "", f"namespace Order85Numerics.Cap14Band.Terminal{m}", "",
            f"def prices : Prices := ⟨{', '.join(map(str,(floor,a0,u0,*data)))}⟩", ""]
    if priced:
        text += emit_rows(m,weights,tables[m])
    row = "potential.rows" if priced else "(fun _ => (0,0))"
    for n in ORDERS:
        if m >= n:
            continue
        blocks = (gap_count(n,m)+7)//8
        text += OPTIONS + [f"private theorem margins{n} : (List.range (gapCount {n} {m})).all",
                           f"    (marginEntry {n} {m} prices {row}) = true := by"]
        if blocks == 0:
            text += ["  decide +kernel",""]
        else:
            disjunction,patterns = cases(blocks)
            text += [f"  apply margins_of_slices (b := {blocks}) (by decide)",
                     "  intro i hi",
                     f"  rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel",""]
    text += [f"def certificate : {'Certificate' if priced else 'OrdinaryCertificate'} {m} prices where",
             "  potential := potential" if priced else "  unpriced := rfl",
             "  margins := by","    intro n lo hi order"]
    disjunction = " ∨ ".join(f"n = {n}" for n in ORDERS)
    patterns = " | ".join("rfl" for _ in ORDERS)
    text += [f"    rcases (show {disjunction} by omega) with {patterns}"]
    text += [f"    · exact margins{n}" if m<n else "    · omega" for n in ORDERS]
    text += ["",f"end Order85Numerics.Cap14Band.Terminal{m}",""]
    return '\n'.join(text)


def replay(tables):
    total=0
    for n,expected in zip(ORDERS,EXPECTED):
        C=contact(n)
        margins=[]
        for k in range((C//18-18)//8+1):
            m=n-1-k
            assert m in TERMINALS
            F,*_=baseline(m)
            base=18+8*k
            for D in range(base,C//18+1):
                y=(C-18*D)//28
                upper=20*n+2*y-D
                for B in range(base,D+1):
                    g,z=D-B,B-base
                    cost=4*F+40*(k+1)-2*allowance(14,27,k,g)
                    if cost-2*z>upper or not feasible(k,g,z,n):
                        continue
                    assert 4*z<=C-14*(cost-20*n)-32*(base+g)
                    assert m in tables
                    (_,u,_,_,rho),(lam,mu,_) = exact_prices(m)
                    margins.append(4*m*u+mu*y+tables[m][k][g]-(2*lam-mu+rho)*z-lam*upper)
        assert min(margins)==expected,(n,min(margins),expected)
        total+=len(margins)
        print(n,len(margins),min(margins))
    assert total==121009,total


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    tables={m:table(m,exact_prices(m)[1]) for m in range(54,69)}
    replay(tables)
    folder=Path(__file__).resolve().parent/"OrderCap14BandNumerics"
    folder.mkdir(exist_ok=True)
    files={f"Terminal{m}.lean":module(m,tables) for m in TERMINALS}
    files["Certificates.lean"]="".join(f"import OrderCap14BandNumerics.Terminal{m}\n" for m in TERMINALS)
    for name,text in files.items():
        p=folder/name
        if args.check:
            assert p.read_text(encoding="utf8")==text,name
        elif not p.exists() or p.read_text(encoding="utf8")!=text:
            p.write_text(text,encoding="utf8")


if __name__ == "__main__":
    main()
