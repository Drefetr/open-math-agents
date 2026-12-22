import Order67G11NineteenColourOrder
import Order67G11TwentyOneColourScan
import Order67G11NineteenColourDeficiency
import Order67G11TriangleLiftCoverage
import Order67G11MixedLedger
import Order67G11Star

/-! Under a good colouring, the sum of the two comparison deficiencies is
nonnegative. Mixed contact inequalities and the bound for physical stars force it to be strictly negative. -/
namespace Erdos151.Order67.G11.TwentyOne
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna
open scoped Classical

theorem small_child (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 21) (v : Fin 67)
    (loss : 4 ≤ highBareContacts G v + (if 6 ≤ bareDegree G v then 1 else 0)) :
    66-G.degree v+(X v).I.card ≤ 59 :=
  order_after_seventeen_loss G X h4 cap hc v loss

namespace Colour

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 21)

variable (x : Fin 67 → Nat)

noncomputable def physical (v : Fin 67) : Int :=
  score (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) (X v).low (x v)

include h4 cap hc

theorem lower (total : 0 ≤ ∑ v, doubleDeficiency (liftedTriangleRow 12) (G.degree v) (bareDegree G v) (x v)) :
    0 ≤ ∑ v, physical G X x v := by
  have ledgerSum := mixed_ledger_nonneg G X R P paidPairs paidMarks convexSteps h4 cap le_rfl hc
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have star := star_balance_nonneg G X hd
    (fun v => strongContactFloorAt 67 13 (G.degree v) (bareDegree G v))
    (fun v => strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl)
  unfold physical score
  rw [sum_add_distrib, ← mul_sum]
  refine add_nonneg (mul_nonneg (by decide : 0 ≤ starWeight) star) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_assoc]
  exact add_nonneg (mul_nonneg (by decide : 0 ≤ colour) total) ledgerSum

theorem upper (heq : Erdos151.Order67.highCount G = 21) (hx : ∀ v, bareDegree G v ≤ x v ∧ x v ≤ G.degree v) :
    (∑ v, physical G X x v) < 0 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X x v ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have part := original_partition G v
    have point := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have bound := score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v)
      (small_child G X h4 cap hc v) (X v).lookup point (hx v)
    exact bound.trans (by split <;> omega)
  have h := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  change _ ≤ (67 : Int)*low + ((highSet G).card : Int)*(high-low) at h
  rw [show (highSet G).card = 21 from heq] at h
  exact lt_of_le_of_lt h (by decide)

#print axioms lower
#print axioms upper
end Colour

theorem marked_noncolourable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (heq : Erdos151.Order67.highCount G = 21) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  have hc := heq.le
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  obtain ⟨x,hx,total⟩ := colour_deficiency (lifted_triangle_covered (by decide : 12 ≤ 13)) G cap good
  exact not_lt_of_ge (Colour.lower G X h4 cap hc x total) (Colour.upper G X h4 cap hc x heq hx)

#print axioms marked_noncolourable
end Erdos151.Order67.G11.TwentyOne
