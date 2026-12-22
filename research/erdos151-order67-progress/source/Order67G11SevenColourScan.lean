import Order67G11SevenTerms
import Order67G11ExtendedColourScan
import Order67G11TwentyFiveColourScan

/-! The empty live set uses only the unflagged local bound. -/
namespace Erdos151.Order67.G11.Seven.Colour
open Extended G12 Generalisation12.Luna G11Core
open Double (rates eligible)

def unit (T : TwentyFive.Colour.Offer) := T.width / 10

def population (K : Nat) (T : TwentyFive.Colour.Offer) (zRate zFloor x : Nat) :=
  Band.population T.base (Double.rates K).highs x 0 -
    (unit T : Int)*38685 - Int.ofNat (zRate * zFloor)

def score (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) (d b k t m : Nat) : Int :=
  Extended.Colour.score K T rho U d b k t m -
    (unit T : Int) * 3 * Frontier.Transfer.psi d b

def checkProfile (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) (d b k t : Nat) : Bool :=
  if eligible d b k t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score K T rho U d b k t m ≤ Band.localBound T.base false b)
  else true

def test (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile K T rho U d b k t

structure Passed (K : Nat) (T : TwentyFive.Colour.Offer) (rho : Nat) (U : Terms) : Prop where
  pairsOk : Triple.checkPairs T.base.L T.rebate rho = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : test K T rho U = true
  priced : T.base.L.nu = 0

theorem Passed.score_le {rho : Nat} {U : Terms} {T : TwentyFive.Colour.Offer} {K : Nat} (ok : Passed K T rho U)
    {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (h : eligible d b k t)
    (prof : linkProfile (d-b) k = some (m,w)) :
    score K T rho U d b k t m ≤ Band.localBound T.base false b := by
  have hit := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos h,prof] at hit
  exact of_decide_eq_true hit

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate a c : Nat) :=
  test K T rho (terms zRate false a c)

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate a c : Nat) :=
  Passed K T rho (terms zRate false a c)

#print axioms Passed.score_le
end Erdos151.Order67.G11.Seven.Colour
