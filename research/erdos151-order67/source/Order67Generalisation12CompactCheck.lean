import Init

/-! Signed, scaled arithmetic for the two successive labelled graph bounds. -/
namespace Erdos151.Order67.G12

structure Stage where
  K : Nat
  s : Nat
  n : Nat
  z : Nat
  a : Int
  c : Int
  g : Int
  ell : Int
  floors : Array Int
  cut11 : Bool := false
  cut12 : Bool := false

def floors11 : Array Int := #[16890,18432,19814,21080,22463,24008]
def floors12 : Array Int := #[20521,21718,22932,24184,25522,26967,28471]

def firstStage : Stage := ⟨15,12,60,31,1,3,2,9,floors11,false,false⟩
def fourteenStage : Stage := ⟨14,13,67,31,2,7,4,27,floors12,false,false⟩
def fifteenStage : Stage := ⟨15,13,67,31,2,7,3,28,floors12,true,true⟩

def privateCap : Nat → Nat
  | 0 => 0
  | i+1 =>
    let n := privateCap i+i+2
    n-(n*(i+1))%2

def poolBudget (A : Stage) (d b : Nat) : Nat :=
  ((List.range (A.s-d+1)).map fun p =>
    let j := A.s+1-d-p
    2*(A.s+4)*p+2*b*j+(d-b)*privateCap j).foldl max 0

def contactFloor (A : Stage) (d b : Nat) : Nat :=
  4*(A.n-1-d)-poolBudget A d b

def linkProfile (h k : Nat) : Option (Nat × Nat) :=
  if h=0 then if k=0 then some (0,0) else none
  else if 1≤k ∧ k<h then
    let delta := (h-2)/k+1
    let m := max ((h*delta+1)/2) (max (k*delta) (min ((3*h+1)/2) (h-1+(h-2-k)^2)))
    if delta≤k ∧ 2*m≤h*k then some (m,m-k*delta) else none
  else none

def childBase (A : Stage) := A.n-1-A.s
def childOrder (A : Stage) (d k : Nat) := A.n-1-d+k
def childMax (A : Stage) := childBase A + A.floors.size-1

def typeAllowed (A : Stage) (d b k t : Nat) : Bool :=
  let h := d-b
  decide (d≤A.s ∧ b≤d ∧ k≤h ∧ t≤b ∧ childOrder A d k≤childMax A ∧
    contactFloor A d b ≤ 2*(4*(b-t)+(A.s-1)*t+(A.s-2)*h) ∧
    (h=0 → ((b=11 ∧ A.cut11=true) ∨ (b=12 ∧ A.cut12=true)) → b-7≤t))

def scaledScore (A : Stage) (d b k t m w : Nat) : Int :=
  let h : Int := Int.ofNat (d-b)
  let i : Int := if 6≤b then 1 else 0
  let di : Int := d
  let bi : Int := b
  let ki : Int := k
  let ti : Int := t
  let si : Int := A.s
  let z : Int := A.z
  let eta := z*(si-5)
  let f := A.floors[childOrder A d k-childBase A]?.getD 0
  let r := (Int.ofNat A.n-2*di)*(100*di-z*h)-2*f+
    2*(100*(si-1)+z-eta)*ki+2*(100-z)*(Int.ofNat w)+
    2*h*max 0 (eta-100*si+100*di-z*h)
  let W := ti*(ti-1+2*i)
  let ell : Int := contactFloor A d b
  let C := 2*((di-1)*bi+Int.ofNat ((d-b)*(d-b-1)/2)-Int.ofNat m-W)-ell
  let D := 2*(ti*(bi-1)-W)+i*(2*(si-2)*h-ell)
  let E := ti-i*bi
  A.a*r+100*(A.c*C+A.g*D+2*A.ell*E)

def scoresAt (A : Stage) (d b k t : Nat) : Option Int :=
  if typeAllowed A d b k t then
    (linkProfile (d-b) k).map fun mw => scaledScore A d b k t mw.1 mw.2
  else none

def rowBound (A : Stage) (lo hi : Int) (d b k t : Nat) : Bool :=
  match scoresAt A d b k t with
  | none => true
  | some z => decide (z≤if b<6 then lo else hi)

def scanDegree (A : Stage) (lo hi : Int) (d : Nat) : Bool :=
  (List.range (d+1)).all fun b => (List.range (d-b+1)).all fun k =>
    (List.range (b+1)).all fun t => rowBound A lo hi d b k t

def scan (A : Stage) (lo hi : Int) : Bool :=
  (List.range (A.s+1)).all (scanDegree A lo hi)

theorem score_bound_of_scan {A : Stage} {lo hi z : Int} {d b k t : Nat}
    (ok : scan A lo hi=true) (hd : d≤A.s) (hb : b≤d) (hk : k≤d-b) (ht : t≤b)
    (hz : scoresAt A d b k t=some z) : z≤if b<6 then lo else hi := by
  have cut {n : Nat} {f : Nat → Bool} {j : Nat} (h : (List.range n).all f=true) (hj : j<n) :
      f j=true := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have h₁ := @cut (A.s+1) _ d ok (by omega)
  have h₂ := @cut (d+1) _ b h₁ (by omega)
  have h₃ := @cut (d-b+1) _ k h₂ (by omega)
  have h₄ := @cut (b+1) _ t h₃ (by omega)
  simpa only [rowBound,hz,decide_eq_true_eq] using h₄

def globalScore (A : Stage) (lo hi : Int) (H : Nat) : Int :=
  (Int.ofNat A.n-Int.ofNat H)*lo+Int.ofNat H*hi+400*(Int.ofNat H)*(Int.ofNat H-1)*(A.c+A.g)

def highScan (A : Stage) (lo hi ceiling : Int) : Bool :=
  (List.range (A.K+1)).all fun H => decide (globalScore A lo hi H≤ceiling)

theorem global_bound_of_scan {A : Stage} {lo hi ceiling : Int} {H : Nat}
    (ok : highScan A lo hi ceiling=true) (hH : H≤A.K) : globalScore A lo hi H≤ceiling := by
  exact of_decide_eq_true (List.all_eq_true.mp ok H (List.mem_range.mpr (by omega)))

#print axioms score_bound_of_scan
#print axioms global_bound_of_scan
end Erdos151.Order67.G12
