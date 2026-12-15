import Order67G11BandScan
import Order67G11PoolData
import Order67G11StarData
import Order67G11TwentyOneTablesData

/-! Finite upper bounds for each of five possible lower bounds at order 67.
All active terms use the union of the critical supports. A vertex
contributes the star saving in the weight and pays the same star contact
charge as in the colourable case. -/
namespace Erdos151.Order67.G11.TwentyOne
open G12 Generalisation12.Luna G11Core

def childTable (b t : Nat) : Table :=
  match t + (if 6 ≤ b then 1 else 0) with
  | 0 => table21
  | 1 => table20
  | 2 => table19
  | 3 => table18
  | 4 => table17
  | 5 => table16
  | 6 => table15
  | 7 => table14
  | _ => table13

structure Requirement where
  weight : Nat
  energy : Nat
  excess : Nat
  mass : Nat
  shortfall : Nat
  target : Nat

def reqA : Requirement := ⟨18,15,0,20,10,23479⟩
def reqB : Requirement := ⟨8,4,10,12,3,10545⟩
def reqC : Requirement := ⟨10,18,1,16,6,13639⟩
def reqD : Requirement := ⟨10,12,16,85,11,14902⟩
def reqE : Requirement := ⟨0,1,0,0,0,78⟩

def Requirement.evaluate (r : Requirement) (W T E g δ : Nat) : Nat :=
  r.weight * W + r.energy * T + r.excess * E + r.mass * g + r.shortfall * δ

def Requirement.localCost (r : Requirement) (f : Bool) (d b k : Nat) : Nat :=
  let h := d-b
  r.evaluate (d+b-starBonus d b k) (if f then h-7 else 0) (if f then h-8 else 0)
    (if f then (if 9 ≤ h then 1 else 0) else 0) (if f then 5-b else 0)

structure Offer where
  base : Band.Certificate
  scale : Nat
  star : Nat

def population (T : Offer) (r : Requirement) (x : Nat) : Int :=
  Band.population T.base 21 x 20 - (T.scale : Int)*r.target

def score (T : Offer) (r : Requirement) (f : Bool) (d b k t m y : Nat) : Int :=
  Band.score T.base 21 childTable f d b k t m y +
    (T.scale : Int) * r.localCost f d b k +
    (T.star : Int) * starBalance d b k t (strongContactFloor d b)

def checkCase (T : Offer) (r : Requirement)
    (d b k t m y : Nat) : Bool :=
  decide (score T r false d b k t m y ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k → score T r true d b k t m y ≤ Band.localBound T.base true b))

def checkProfile (T : Offer) (r : Requirement)
    (d b k t : Nat) : Bool :=
  if (4 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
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
    (hq : 4 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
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
end Erdos151.Order67.G11.TwentyOne
