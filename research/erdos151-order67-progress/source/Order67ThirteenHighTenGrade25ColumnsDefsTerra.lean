import Order67ThirteenHighTenExteriorHistogramCheck

/-! Tiny single-terminal four-column equality certificate. -/
namespace Erdos151.Order67.RankTenJoint.Grade25Columns

def grade (s i : Nat) : Nat :=
  if s=0 then (if i=0 then 8 else 10)
  else if s=1 then (if i=2 then 10 else 9)
  else if s=2 then (if i=0 then 9 else 10)
  else 10

def tens (s : Nat) : Nat := if s=0 then 2 else if s=1 then 1 else if s=2 then 2 else 3
def nines (s : Nat) : Nat := if s=1 then 2 else if s=2 then 1 else 0
def eights (s : Nat) : Nat := if s=0 then 1 else 0

def columnWitness (n c0 c1 c2 c f0 f1 f2 s : Nat) : Bool :=
  let t := f0+f1+f2
  let total := c0+c1+c2+c
  let m := tens s
  let j := nines s
  let k := eights s
  decide (total ≤ 8+n ∧ (c0-2)+(c1-2)+(c2-2)+(c-2)≤4 ∧
    grade s 0≤7+c0+f0 ∧ grade s 1≤7+c1+f1 ∧ grade s 2≤7+c2+f2 ∧
    (grade s 0=10 → 19≤3*c0+5*f0) ∧
    (grade s 1=10 → 19≤3*c1+5*f1) ∧
    (grade s 2=10 → 19≤3*c2+5*f2) ∧
    (grade s 0=9 → c0≠2 ∨ f0≠0) ∧
    (grade s 1=9 → c1≠2 ∨ f1≠0) ∧
    (grade s 2=9 → c2≠2 ∨ f2≠0) ∧
    c+4*m+j≤total ∧ c+5*m+2*j+k≤total+t ∧
    28+max (if t=3 then n else 0) (n-c)≤24+2*m+j)

def noColumnWitnessBlock (n s : Nat) : Bool :=
  (List.range 9).all fun c0 => (List.range 9).all fun c1 =>
  (List.range 9).all fun c2 => (List.range 9).all fun c =>
  (List.range 2).all fun f0 => (List.range 2).all fun f1 =>
  (List.range 2).all fun f2 => !columnWitness n c0 c1 c2 c f0 f1 f2 s

end Erdos151.Order67.RankTenJoint.Grade25Columns
