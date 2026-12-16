import Order67G11ExtendedTerms
import Order67G11TwentyFiveColourScan

/-! The empty live set uses only the unflagged local bound. -/
namespace Erdos151.Order67.G11.Extended.Colour
open G12 Generalisation12.Luna G11Core
open Double (rates eligible)

def population (K : Nat) (T : TwentyFive.Colour.Offer) (zRate zFloor x E s : Nat) :=
  TwentyFive.Colour.population T x E s (rates K) - Int.ofNat (zRate * zFloor)

def score (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) (d b k t m : Nat) : Int :=
  TwentyFive.Colour.score T d b k t m (rates K) + adjust K T.base.L T.rebate rho U 0 false d b t

def checkProfile (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) (d b k t : Nat) : Bool :=
  if eligible d b k t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score K T rho U d b k t m ≤ Band.localBound T.base false b)
  else true

def scan (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile K T rho U d b k t

structure Valid (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) : Prop where
  pairsOk : Triple.checkPairs T.base.L T.rebate rho = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : scan K T rho U = true
  priced : T.base.L.nu = 0

theorem Valid.score_le {rho : Nat} {U : Terms} {T : TwentyFive.Colour.Offer} {K : Nat} (ok : Valid K T rho U)
    {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (h : eligible d b k t)
    (prof : linkProfile (d-b) k = some (m,w)) :
    score K T rho U d b k t m ≤ Band.localBound T.base false b := by
  have hit := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos h,prof] at hit
  exact of_decide_eq_true hit

#print axioms Valid.score_le
end Erdos151.Order67.G11.Extended.Colour
