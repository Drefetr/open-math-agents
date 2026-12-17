import Order67G11ElevenPairs
import Order67G11EightTerms
import Order67G11ExtendedThresholds
import Order67G11ExtendedColourScan
import Order67G11TwentyFiveColourScan

/-! Colourable eleven-heavy certificates. The empty live set uses the
unflagged local bound, with the stronger low-root gain and the same
cold schedule support as the uncoloured case. -/
namespace Erdos151.Order67.G11.Eleven.Colour
open Extended G12 Generalisation12.Luna G11Core
open Double (rates eligible)

def factor (early : Bool) : Nat := if early then 6 else 10

def lower (early : Bool) : Nat := if early then 7666 else 12903

def unit (T : TwentyFive.Colour.Offer) (early : Bool) := T.width / factor early

def terms (P : Schedule) (zRate : Nat) : Terms :=
  ⟨rawPlus,Eight.clip P.cut126 P.cut128,fun _ _ => 0,zRate⟩

def population (K : Nat) (T : TwentyFive.Colour.Offer) (zRate zFloor : Nat) (early : Bool) (x : Nat) :=
  Band.population T.base (Double.rates K).highs x 0 -
    (unit T early : Int) * 3 * lower early - Int.ofNat (zRate * zFloor)

def score (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (P : Schedule) (early : Bool) (d b k t m : Nat) : Int :=
  Extended.Colour.score K T rho (terms P zRate) d b k t m -
    Int.ofNat (P.bonus T.base.L false d b t) -
    (unit T early : Int) * 3 * Frontier.Transfer.psi d b -
    (if d = 13 ∧ b < 6 then
      Int.ofNat (Triple.difference (Pure.entry T.base.L false d b t) rho)
    else 0)

def checkProfile (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (P : Schedule) (early : Bool) (d b k t : Nat) : Bool :=
  if eligible d b k t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => decide (score K T rho zRate P early d b k t m ≤ Band.localBound T.base false b)
  else true

def test (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (P : Schedule) (early : Bool) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile K T rho zRate P early d b k t

structure Passed (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (P : Schedule) (early : Bool) : Prop where
  pairsOk : Eleven.checkPairs T.base.L T.rebate rho P.stage P.lam4 P.lam5 P.lam6 P.limitRate = true
  marksOk : TwentyFour.Clip.marks T.base.L = true
  steps : ∀ f, mixedSteps (T.base.L.prices f) = true
  casesOk : test K T rho zRate P early = true
  priced : T.base.L.nu = 0

theorem Passed.score_le {rho zRate : Nat} {P : Schedule} {early : Bool} {T : TwentyFive.Colour.Offer} {K : Nat} (ok : Passed K T rho zRate P early)
    {d b k t m w : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (h : eligible d b k t)
    (prof : linkProfile (d-b) k = some (m,w)) :
    score K T rho zRate P early d b k t m ≤ Band.localBound T.base false b := by
  have hit := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos h,prof] at hit
  exact of_decide_eq_true hit

abbrev scan (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (a c s l h k : Nat) (early : Bool) :=
  test K T rho zRate ⟨a,c,s,l,h,k,0⟩ early

abbrev Valid (K : Nat) (T : TwentyFive.Colour.Offer) (rho zRate : Nat) (a c s l h k : Nat) (early : Bool) :=
  Passed K T rho zRate ⟨a,c,s,l,h,k,0⟩ early

end Erdos151.Order67.G11.Eleven.Colour
