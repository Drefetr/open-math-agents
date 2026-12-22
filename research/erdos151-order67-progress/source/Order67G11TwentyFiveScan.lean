import Order67G11TwentyFiveSpec

/-! Cover both root types at every possible retained size and received
count. Each additional price has a matching hypothesis on its use. -/
namespace Erdos151.Order67.G11.TwentyFive
open G12 Generalisation12.Luna G11Core

def checkCase (T : Offer) (r : Requirement)
    (d b k t m y : Nat) (K : Budget := standard) : Bool :=
  decide (score T r false d b k t m y K ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t) → score T r true d b k t m y K ≤ Band.localBound T.base true b))

def checkProfile (T : Offer) (r : Requirement)
    (d b k t : Nat) (K : Budget := standard) : Bool :=
  if ((11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5) ∨ K.width ≤ 21) ∧
      d+b ≤ K.width ∧ K.raw d b t ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun y => checkCase T r d b k t m y K
  else true

def scan (T : Offer) (r : Requirement) (K : Budget := standard) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile T r d b k t K

structure Valid (T : Offer) (r : Requirement) (K : Budget := standard) : Prop where
  pairsOk : Pure.checkPairs T.base.L T.rebate = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan T r K = true
  priced : K.priceGuard T.base.L = 0
  paidCore : 0 ≤ T.base.core
  spareOk : supplement T.base.L T.outside = true
  useTri : r.triCap = 0 → T.tri = 0
  useOdd : r.oddCap = 0 → T.odd = 0
  useMiss : r.noHit = false → T.miss = 0

theorem Valid.score_le {T : Offer} {r : Requirement}
    {K : Budget} (ok : Valid T r K) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (anchor : (11 ≤ b+k → b-t ≤ 6) ∧ (12 ≤ b+k → b-t ≤ 5))
    (prof : linkProfile (d-b) k = some (m,w))
    (limit : d+b ≤ K.width) (cost : K.raw d b t ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t)) :
    score T r f d b k t m y K ≤ Band.localBound T.base f b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro (Or.inl anchor) (And.intro limit cost)),prof] at h
  have atY := checked_entry h hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

#print axioms Valid.score_le
end Erdos151.Order67.G11.TwentyFive
