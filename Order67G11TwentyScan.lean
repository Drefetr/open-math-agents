import Order67G11BandScan
import Order67G11StarData
import Order67G11TwentyTablesData

/-! Finite upper bounds for each of five possible lower bounds at order 67.
The active support in the score is the same one that witnesses the
marked incidence sum in the corresponding lower bound. -/
namespace Erdos151.Order67.G11.Twenty
open G12 Generalisation12.Luna

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table20
  | 1 => table19
  | 2 => table18
  | 3 => table17
  | 4 => table16
  | 5 => table15
  | 6 => table14
  | 7 => table13
  | _ => table12

structure Requirement where
  weight : Nat
  energy : Nat
  excess : Nat
  mass : Nat
  shortfall : Nat
  target : Nat

def reqA : Requirement := ⟨30,21,0,3,20,38608⟩
def reqB : Requirement := ⟨14,16,16,4,7,18896⟩
def reqC : Requirement := ⟨18,75,0,4,17,27023⟩
def reqD : Requirement := ⟨0,0,0,1,0,140⟩
def reqE : Requirement := ⟨0,1,0,0,0,78⟩

def Requirement.evaluate (r : Requirement) (W T E g δ : Nat) : Nat :=
  r.weight * W + r.energy * T + r.excess * E + r.mass * g + r.shortfall * δ

def Requirement.localCost (r : Requirement) (f : Bool) (d b : Nat) : Nat :=
  let h := d-b
  r.evaluate (d+b) (h-7) (h-8) (if f then (if 9 ≤ h then h else 0) else 0)
    (if 8 ≤ h then 5-b else 0)

structure Offer where
  base : Band.Certificate
  scale : Nat
  star : Nat

def population (T : Offer) (r : Requirement) (x : Nat) : Int :=
  Band.population T.base 20 x 20 - (T.scale : Int)*r.target

def score (T : Offer) (r : Requirement) (f : Bool) (d b k t m y : Nat) : Int :=
  Band.score T.base 20 childTable f d b k t m y +
    (T.scale : Int) * r.localCost f d b +
    (T.star : Int) * starBalance d b k t (strongContactFloor d b)

def checkCase (T : Offer) (r : Requirement)
    (d b k t m y : Nat) : Bool :=
  decide (score T r false d b k t m y ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k → score T r true d b k t m y ≤ Band.localBound T.base true b))

def checkProfile (T : Offer) (r : Requirement)
    (d b k t : Nat) : Bool :=
  if (3 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all (checkCase T r d b k t m)
  else true

def scan (T : Offer) (r : Requirement) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile T r d b k t

structure Valid (T : Offer) (r : Requirement) : Prop where
  pairsOk : Band.pairs T.base.L = true
  marksOk : Band.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T r = true
  noNu : T.base.L.nu = 0
  paidCore : 0 ≤ T.base.core

theorem Valid.score_le {T : Offer} {r : Requirement}
    (ok : Valid T r) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : 3 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k) :
    score T r f d b k t m y ≤ Band.localBound T.base f b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  have atY := checked_entry h hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

#print axioms Valid.score_le
end Erdos151.Order67.G11.Twenty
