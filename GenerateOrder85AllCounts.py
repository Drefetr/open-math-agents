"""Generate and replay the order-85 all-count certificate."""
import argparse
from pathlib import Path

from GenerateOrder85High19 import prices as prior_prices, feasible
from GenerateOrder85High24 import table5
from GenerateOrder85High26 import OPTIONS, cases, dispatch
from GeneralComparisonProbe import allowance, SEEDS

params={19:(0,255,13,143,36,656),20:(0,244,14,122,36,604),21:(3,213,14,113,32,836),22:(1,215,15,93,36,240),23:(1,205,14,97,36,328),24:(1,195,13,100,36,434),25:(1,185,12,102,32,616),26:(-1,185,11,103,36,116),27:(0,171,13,76,40,569),28:(0,162,13,70,56,944),29:(0,153,12,73,60,1851),30:(0,146,13,57,60,2470)}
def priced_table(k,lam,mu,rho):
    if not rho: return table5(k,lam,mu)
    out=[]
    for j in range(k+1):
        top=277-(18+8*k)+14*(k-j)
        if j==0: out.append([lam*(28-2*min(5,g//27)) for g in range(top+1)]); continue
        prev=out[-1]; row=[]
        for g in range(top+1):
            best=60000
            for s in range(min(5,g//(27+j))+1):
                hi=min(85-k+j,g//s) if s else 85-k+j
                lo=27+j
                pivot=g//(s+1)
                hs={lo,hi,min(hi,max(lo,pivot)),min(hi,max(lo,pivot+1))}
                for e in range(7-s):
                    V=max(h*e+max(0,5-s-e)*min(h,g-h*s) for h in hs)
                    if V<18+8*j: continue
                    best=min(best,*(lam*(40-4*s)-mu*w+rho*e+prev[g+14-2*s-w] for w in range(e,7-s)))
            row.append(best)
        assert all(a>=b for a,b in zip(row,row[1:])) and max(row)<65536
        out.append(row)
    return out

def prices():
    for k, floor, baseline, (a,u), (t,v) in prior_prices():
        if k in params:
            a,u,t,v,rho,margin = params[k]
        else:
            rho = 0
            margin = {16:1692,17:1492,18:248,31:None,32:None}[k]
        yield k, floor, baseline, (a,u), (t,v), rho, margin


def emit_rows(k, weight, loss, rho):
    rows = priced_table(k, weight, loss, rho)
    packed = [f"({len(row)}, {sum(x << (16*i) for i,x in enumerate(row))})" for row in rows]
    text = ["private def values : Nat → Prod Nat Nat",
            *[f"  | {j} => {entry}" for j,entry in enumerate(packed)], "  | _ => (0, 0)", ""]
    for j,row in enumerate(rows):
        blocks = (len(row)+15)//16
        disjunction, patterns = cases(blocks)
        text += OPTIONS + [f"private theorem row{j} : AllCounts.verifyRow values {k} {weight} {loss} {rho} {j} = true := by",
                           f"  apply AllCounts.verifyRow_of_slices (b := {blocks}) rfl (by decide)",
                           "  intro i hi",
                           f"  rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", ""]
    text += [f"def potential : Potential {k} {weight} {loss} {rho} where", "  rows := values",
             "  checked := by", "    intro j hj"]
    branches = dispatch(0,k,"    ")
    for pos in range(len(branches)-2,-1,-1):
        if branches[pos].endswith("· "):
            branches[pos] += branches.pop(pos+1).lstrip()
    return text + branches + [""]


def module(k, floor, baseline, main, inactive, rho):
    a,u = main
    t,v = inactive
    weight,loss = 84-k-2*a,4*(t-a)
    text = ["import Order85AllCountsNumerics"]
    if not rho:
        text += [f"import Order85High19Numerics.Depth{k}"]
    text += ["",f"namespace Order85Numerics.AllCounts.Depth{k}","",
             "open Order85Numerics.High26 (Prices)", "",
             f"def prices : Prices := ⟨{floor}, {a}, {u}, {t}, {v}, {baseline[0]}, {baseline[1]}⟩", "",
             f"def rho : Nat := {rho}", ""]
    if rho:
        text += emit_rows(k,weight,loss,rho)
    else:
        text += [f"def potential : Potential {k} {weight} {loss} rho :=",
                 f"  Potential.ofUnpriced Order85Numerics.High19.Depth{k}.potential",""]
    blocks = (277-(18+8*k)+4)//4
    disjunction,patterns = cases(blocks)
    text += OPTIONS + [f"def certificate : Certificate {k} prices rho where",
             "  potential := potential", "  margins := by",
             f"    apply margins_of_slices (b := {blocks}) (by decide)",
             "    intro i hi",
             f"    rcases (show {disjunction} by omega) with {patterns} <;> decide +kernel", "",
             f"end Order85Numerics.AllCounts.Depth{k}", ""]
    return '\n'.join(text)


def replay():
    for k,F,bline,(a,u),(t,v),rho,expected in prices():
        m=84-k; lam=m-2*a; mu=4*(t-a)
        assert 0<=mu<=lam and 4*(v-u)+10*mu>=0
        assert all(s*d+b<=d*d+SEEDS[13][m-d-1]
                   for s,b in [bline,(a,u),(t,v)] for d in range(15))
        assert (m-2*bline[0])*(F-1)<m*bline[1]
        root=priced_table(k,lam,mu,rho)[k]
        base=18+8*k; margins=[]
        for d in range(base,278):
            y=(4988-18*d)//28; upper=1700+2*y-d
            for B in range(base,d+1):
                g,z=d-B,B-base
                if 4*F+40*(k+1)-2*z-2*allowance(14,27,k,g)>upper or not feasible(k,g,z,85):
                    continue
                margins.append(4*m*u+mu*y+root[g]-(2*lam-mu+rho)*z-lam*upper)
        ans=min(margins,default=None)
        assert ans==expected,(k,ans,expected)
        print(k,len(margins),ans)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    replay()
    folder = Path(__file__).resolve().parent / "Order85AllCountsNumerics"
    folder.mkdir(exist_ok=True)
    files = {f"Depth{k}.lean": module(k, *row[:-1]) for k, *row in prices()}
    files["Certificates.lean"] = "".join(f"import Order85AllCountsNumerics.Depth{k}\n" for k, *_ in prices())
    for name, text in files.items():
        path = folder / name
        if args.check:
            assert path.read_text(encoding="utf8") == text, name
        elif not path.exists() or path.read_text(encoding="utf8") != text:
            path.write_text(text, encoding="utf8")


if __name__ == "__main__":
    main()
