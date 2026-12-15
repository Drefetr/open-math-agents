import Order67G11PureCheck
import Order67G11LeafData
import Order67G11StarData
import Order67G11TwentyThreeTablesData

/-! Finite comparisons for the four alternatives of the twenty-three-high
proof. The weight is tripled to count the leaf correction exactly.
Only adjacency and membership in the actual live set select a rate. -/
namespace Erdos151.Order67.G11.TwentyThree
open G12 Generalisation12.Luna G11Core

structure Requirement where
  weight : Nat
  energy : Nat
  excess : Nat
  mass : Nat
  shortfall : Nat
  target : Nat

def reqA : Requirement := ⟨25,42,27,36,57,98334⟩
def reqC : Requirement := ⟨22,51,36,51,36,87543⟩
def reqD : Requirement := ⟨23,42,72,75,39,92511⟩
def reqE : Requirement := ⟨0,3,0,0,0,234⟩

def Requirement.evaluate (r : Requirement) (W T E g δ : Nat) : Nat :=
  r.weight * W + r.energy * T + r.excess * E + r.mass * g + r.shortfall * δ

def Requirement.localCost (r : Requirement) (f : Bool) (d b k : Nat) : Nat :=
  let h := d-b
  r.evaluate (3*(d+b)-leafBonus d b k) (if f then h-7 else 0) (if f then h-8 else 0)
    (if f then (if 9 ≤ h then 1 else 0) else 0) (if f then 5-b else 0)

structure Offer where
  base : Band.Certificate
  scale : Nat
  star : Nat
  rebate : Pure.Rebate

def population (T : Offer) (r : Requirement) (x : Nat) : Int :=
  Band.population T.base 23 x 21 - (T.scale : Int)*r.target

def score (T : Offer) (r : Requirement) (f : Bool) (d b k t m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let floor := (childTable b t).price (66-d+k)
  T.base.deletion * deletionTerm 67 d h k (tailBound h k) y 33 floor +
    T.base.balance * ((k : Int)-y) +
    Pure.charge T.base.L T.rebate f d b t (strongContactFloorAt 67 13 d b) +
    Int.ofNat (mixedCost (T.base.L.prices f) d b k M t) +
    (T.scale : Int) * r.localCost f d b k +
    (T.star : Int) * starBalance d b k t (strongContactFloor d b)

def checkCase (T : Offer) (r : Requirement)
    (d b k t m y : Nat) : Bool :=
  decide (score T r false d b k t m y ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t) → score T r true d b k t m y ≤ Band.localBound T.base true b))

def checkProfile (T : Offer) (r : Requirement)
    (d b k t : Nat) : Bool :=
  if 66-d+k < (childTable b t).stop ∧
      (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∧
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
  pairsOk : Pure.checkPairs T.base.L T.rebate = true
  marksOk : Band.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T r = true
  noNu : T.base.L.nu = 0
  paidCore : 0 ≤ T.base.core

theorem Valid.score_le {T : Offer} {r : Requirement}
    (ok : Valid T r) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : 66-d+k < (childTable b t).stop)
    (anchor : (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5))
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t)) :
    score T r f d b k t m y ≤ Band.localBound T.base f b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq (And.intro anchor.1 (And.intro anchor.2 cost))),prof] at h
  have atY := checked_entry h hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

#print axioms Valid.score_le
end Erdos151.Order67.G11.TwentyThree
