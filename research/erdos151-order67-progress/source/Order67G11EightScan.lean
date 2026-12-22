import Order67G11EightTerms

/-! Local checks for the uncoloured case. The upper bound used to
discard infeasible profiles is the basic contact bound. -/
namespace Erdos151.Order67.G11.Eight
open G12 Generalisation12.Luna G11Core
open Double (rates eligible)

def score (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (r : TwentyFive.Requirement) (f : Bool) (d b k t m y : Nat) : Int :=
  TwentyFive.score T r f d b k t m y (rates K) + adjust K T rho zRate P f d b t

def checkCase (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (r : TwentyFive.Requirement) (d b k t m y : Nat) : Bool :=
  decide (score K T rho zRate P r false d b k t m y ≤ Band.localBound T.base false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t) →
      score K T rho zRate P r true d b k t m y ≤ Band.localBound T.base true b))

def checkProfile (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (r : TwentyFive.Requirement) (d b k t : Nat) : Bool :=
  if eligible d b k t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all fun y => checkCase K T rho zRate P r d b k t m y
  else true

def test (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (r : TwentyFive.Requirement) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile K T rho zRate P r d b k t

structure Passed (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (P : Plan) (r : TwentyFive.Requirement) : Prop where
  pairsOk : P.pairs T.base.L T.rebate rho = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : test K T rho zRate P r = true
  priced : T.base.L.nu = 0
  paidCore : 0 ≤ T.base.core
  spareOk : TwentyFive.supplement T.base.L T.outside = true
  useTri : r.triCap = 0 → T.tri = 0
  useOdd : r.oddCap = 0 → T.odd = 0
  useMiss : r.noHit = false → T.miss = 0
  off : P.off

theorem Passed.score_le {rho zRate : Nat} {P : Plan} {K : Nat} {T : TwentyFive.Offer} {r : TwentyFive.Requirement}
    (ok : Passed K T rho zRate P r) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b) (h : eligible d b k t)
    (prof : linkProfile (d-b) k = some (m,w))
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k ∧ (d-b = 8 → b = 5 → 3 ≤ t)) :
    score K T rho zRate P r f d b k t m y ≤ Band.localBound T.base f b := by
  have hit := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos h,prof] at hit
  have atY := checked_entry hit hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

abbrev scan (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c : Nat) (use130 : Bool) (l h : Nat) :=
  test K (clear T) rho zRate (plan ⟨small,a,c,use130,l,h⟩) (Seven.unrestricted r)

abbrev Valid (K : Nat) (T : TwentyFive.Offer) (rho zRate : Nat) (r : TwentyFive.Requirement)
    (small : Bool) (a c : Nat) (use130 : Bool) (l h : Nat) :=
  Passed K (clear T) rho zRate (plan ⟨small,a,c,use130,l,h⟩) (Seven.unrestricted r)

#print axioms Passed.score_le
end Erdos151.Order67.G11.Eight
