import Order67G11TwentyThreeScan
import Order67G11TwentyFourClipCheck
import Order67G11TwentyFourLedgerCheck
import Order67G11TwentyFourLinkData

/-! Local inequalities at twenty-four highs. They use a strengthened
contact bound, a signed price index, and the degree moment of the same
retained link. No child order or numerical child floor enters the scan. -/
namespace Erdos151.Order67.G11.TwentyFour
open G12 Generalisation12.Luna G11Core

abbrev Requirement := TwentyThree.Requirement
abbrev Offer := TwentyThree.Offer

def reqA : Requirement := ⟨25,0,93,30,18,97338⟩
def reqB : Requirement := ⟨30,69,36,54,54,119418⟩
def reqC : Requirement := ⟨25,39,60,51,45,99396⟩
def reqD : Requirement := ⟨30,60,108,51,66,122478⟩
def reqE : Requirement := ⟨0,3,0,0,0,300⟩

def population (T : Offer) (r : Requirement) (x : Nat) : Int :=
  Band.population T.base 24 x 21 - (T.scale : Int)*r.target

def score (T : Offer) (r : Requirement) (f : Bool) (d b k t m y : Nat) : Int :=
  let h := d-b
  let M := minLink h k m
  T.base.balance * ((k : Int)-y) +
    charge T.base.L T.rebate f d b t (floor d b) +
    Int.ofNat (mixedCost (T.base.L.prices f) d b k M (shift b t)) +
    (T.scale : Int) * r.localCost f d b k +
    (T.star : Int) * starBalance d b k t (strongContactFloor d b)

def checkCase (T : Offer) (r : Requirement)
    (d b k t m y : Nat) : Bool :=
  decide (score T r false d b k t m y ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t) → score T r true d b k t m y ≤ Band.localBound T.base true b))

def checkProfile (T : Offer) (r : Requirement)
    (d b k t : Nat) : Bool :=
  if (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∧
      floor d b ≤ stageUpper 13 d b t then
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
  marksOk : Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T r = true
  noNu : T.base.L.nu = 0
  paidCore : 0 ≤ T.base.core

theorem Valid.score_le {T : Offer} {r : Requirement}
    (ok : Valid T r) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (anchor : (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5))
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : floor d b ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t)) :
    score T r f d b k t m y ≤ Band.localBound T.base f b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro anchor.1 (And.intro anchor.2 cost)),prof] at h
  have atY := checked_entry h hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

#print axioms Valid.score_le
end Erdos151.Order67.G11.TwentyFour
