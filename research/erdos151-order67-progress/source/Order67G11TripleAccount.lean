import Order67G11TwentyFourClip
import Order67G11DoubleConditions

/-! Keep the clipped contribution and the cost of the marked
neighbours separate until both contact inequalities have been used. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open TwentyFour (shift)
open Double (rates)
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)

noncomputable def clipped (v : Fin 67) :=
  4*(26-(if 6 ≤ bareDegree G v then 1 else 0)-highBareContacts G v) +
    2*(∑ y ∈ univ.filter (Bare G v),
      (bareDegree G y-highBareContacts G y-(if bareDegree G v < 6 then 1 else 0))) +
    ∑ y ∈ markedNbrs G v, markedPrice G X y v

noncomputable def debit (v : Fin 67) :=
  ∑ y ∈ markedNbrs G v, 2*shift (bareDegree G y) (highBareContacts G y)

abbrev Boost := Nat → Nat → Nat → Nat

def Available (boost : Boost) : Prop :=
  ∀ v, boost (G.degree v) (bareDegree G v) (highBareContacts G v) ≠ 0 →
    9 ≤ bareDegree G v ∧ (rates 26).raw (G.degree v) (bareDegree G v) (highBareContacts G v) +
      boost (G.degree v) (bareDegree G v) (highBareContacts G v) ≤
      (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v

theorem clip_paid {m : Fin 67 → Nat} (C : Double.Conditions G X 26 m)
    (hc : Erdos151.Order67.highCount G = 26)
    {boost : Boost} (ok : Available G boost) (v : Fin 67) :
    (rates 26).raw (G.degree v) (bareDegree G v) (highBareContacts G v) +
      boost (G.degree v) (bareDegree G v) (highBareContacts G v) +
      debit G v ≤ clipped G X v := by
  refine le_trans (Nat.add_le_add_right ?_ _) (TwentyFour.Clip.mixed_clipped_remaining G X hc.le v)
  change _ ≤ (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) + clipSlack G v
  by_cases z : boost (G.degree v) (bareDegree G v) (highBareContacts G v) = 0
  · have h := C.clip v
    dsimp only at h
    omega
  exact (ok v z).2

theorem equal_rates (d b t : Nat) :
    (rates 26).clip d b t = (rates 26).raw d b t := by
  simp [rates,TwentyFive.Budget.clip,TwentyFive.Budget.raw]

#print axioms clip_paid
end Erdos151.Order67.G11.Triple
