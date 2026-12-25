"""Generate and replay the cap-14 band on the core comparison floors."""
import argparse
from pathlib import Path
from functools import cache

from GenerateOrder85High26 import OPTIONS, cases, dispatch
from GenerateOrder85High19 import feasible
from GenerateOrderCap14Band import exact_prices as old_prices, table
from GeneralComparisonProbe import allowance

CORE13 = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,
          16,19,22,25,28,31,35,40,45,49,54,59,64,70,76,82,88,93,100,106,113,
          122,130,137,146,155,164,174,183,192,203,214,224,236,247,260,272,285,
          296,310,324]
EXTENSION = [337,351,366,382,398,414,430,447,464]
ROWS = {
    54: (148,(1,142),(0,146),(13,57),60),
    55: (158,(3,140),(0,153),(12,73),60),
    56: (166,(4,142),(0,162),(13,70),56),
    57: (174,(2,161),(0,171),(13,76),40),
    58: (184,(4,158),(0,180),(12,93),36),
    59: (194,(4,167),(1,184),(12,102),32),
    60: (204,(4,176),(1,194),(13,100),36),
    61: (213,(3,192),(2,198),(14,97),36),
    62: (225,(5,188),(2,207),(14,104),32),
    63: (235,(5,197),(3,210),(14,113),32),
    64: (245,(5,206),(3,220),(14,122),32),
    65: (256,(4,224),(2,238),(14,131),36),
    66: (268,(4,235),(2,248),(14,140),24),
    67: (281,(6,230),(1,266),(15,138),8),
    68: (293,(7,232),(0,283),(14,159),32),
    69: (305,(5,260),(0,296),(12,192),36),
    70: (318,(6,263),(0,308),(12,203),36),
    71: (331,(7,265),(0,321),(12,213),36),
}

def child(m):
    return CORE13[m] if m<=67 else EXTENSION[min(m-68,8)]

def baseline(m):
    if m in ROWS:
        f,(a,u),*_=ROWS[m]
        return f,a,u
    return max(((m*u+m-2*a-1)//(m-2*a),a,u)
               for a in range(-15,(m+1)//2)
               for u in [min(d*d+child(m-1-d)-a*d for d in range(15))])


ORDERS = range(85,98)
TERMINALS = range(51,97)
EXPECTED = [8,860,1636,2426,3622,4598,5500,6464,6620,5893,5166,4439,3645]


def contact(n):
    return (n+1)*(n-27)


def root(n,m):
    return n-1-m


def gap_count(n,m):
    return max(0,contact(n)//18+1-(18+8*root(n,m)))


def exact_prices(m):
    _,_,(a,u),(t,v),rho = ROWS[m]
    lam,mu = m-2*a,4*(t-a)
    assert 0<=mu<=lam and 4*(v-u)+10*mu>=0
    assert all(s*d+b<=d*d+child(m-1-d) for s,b in [(a,u),(t,v)] for d in range(15))
    return (a,u,t,v,rho),(lam,mu,rho)


def reuse(m,weights):
    return 54<=m<=68 and old_prices(m)[1]==weights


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
    text = ["import OrderCap14CoreBandNumerics"]
    cached = priced and reuse(m,weights)
    if cached:
        text += [f"import OrderCap14BandNumerics.Terminal{m}"]
    text += ["", f"namespace Order85Numerics.Cap14CoreBand.Terminal{m}", "", "open Order85Numerics.Cap14Band (Prices Potential gapCount)", "",
            f"def prices : Prices := ⟨{', '.join(map(str,(floor,a0,u0,*data)))}⟩", ""]
    if cached:
        text += [f"def potential : Potential {m} {weights[0]} {weights[1]} {weights[2]} :=",
                 f"  Cap14Band.Terminal{m}.potential", ""]
    elif priced:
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
    text += ["",f"end Order85Numerics.Cap14CoreBand.Terminal{m}",""]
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
    assert total==161526,total


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    tables={m:[[min(60000,value) for value in row] for row in table(m,exact_prices(m)[1])]
            for m in range(54,72)}
    replay(tables)
    folder=Path(__file__).resolve().parent/"OrderCap14CoreBandNumerics"
    folder.mkdir(exist_ok=True)
    files={f"Terminal{m}.lean":module(m,tables) for m in TERMINALS}
    files["Certificates.lean"]="".join(f"import OrderCap14CoreBandNumerics.Terminal{m}\n" for m in TERMINALS)
    for name,text in files.items():
        p=folder/name
        if args.check:
            assert p.read_text(encoding="utf8")==text,name
        elif not p.exists() or p.read_text(encoding="utf8")!=text:
            p.write_text(text,encoding="utf8")


if __name__ == "__main__":
    main()
