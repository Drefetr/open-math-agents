import Order67G11EighteenOrder
import Order67G11EighteenColourScan
import Order67G11ColourTotal
import Order67G11MixedLedger

/-! A good colouring at eighteen highs would require degree sum at least
1272, counting each bare incidence twice. The mixed contact inequalities
give a strictly smaller upper bound. -/
namespace Erdos151.Order67.G11.Eighteen
open Finset SimpleGraph RootedColoring G12 Generalisation12.Luna
open scoped Classical

namespace Colour

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
  (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
  (hc : Erdos151.Order67.highCount G ≤ 18)

noncomputable def physical (v : Fin 67) : Int :=
  score (G.degree v) (bareDegree G v) (X v).I.card (highBareContacts G v) (X v).low

include h4 cap hc

theorem lower (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    colour*1272 ≤ ∑ v, physical G X v := by
  have degree := colour_degree_total67 G h4 cap good
  have ledgerSum := mixed_ledger_nonneg G X R P paidPairs paidMarks convexSteps h4 cap le_rfl hc
  unfold physical score
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_assoc]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left degree (by decide : 0 ≤ colour)) ledgerSum

theorem upper : (∑ v, physical G X v) + 46754 ≤ colour*1272 := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have localBound (v : Fin 67) : physical G X v ≤
      low + if 6 ≤ bareDegree G v then high-low else 0 := by
    have part := original_partition G v
    have point := (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (lambda_upper G hd v)
    have bound := score_le (hd v) (by omega : bareDegree G v ≤ G.degree v)
      (retention_le G X v) (highBareContacts_le G v)
      (small_child G X h4 cap hc v) (X v).lookup point
    exact bound.trans (by split <;> omega)
  have h := sum_le_sum (s := univ) fun v _ => localBound v
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h
  exact (add_le_add_left h 46754).trans (population (show (highSet G).card ≤ 18 from hc))

#print axioms lower
#print axioms upper
end Colour

theorem marked_noncolourable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 18) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c := by
  intro good
  let X : ∀ v, SharedRoot G v 13 := fun v => Classical.choice (shared_root_exists G v 13 h4 cap)
  have lo := Colour.lower G X h4 cap hc good
  have hi := Colour.upper G X h4 cap hc
  omega

#print axioms marked_noncolourable
end Erdos151.Order67.G11.Eighteen
