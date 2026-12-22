import Order67G11TwentyFourMoment
import Order67G11TwentyFourLinkData
import Order67G11OfferLink

/-! The improved lower bound uses the independent set in the chosen
saturated link. No assumption of triangle witnesses in the link is needed. -/
namespace Erdos151.Order67.G11.TwentyFour
open Finset SimpleGraph Generalisation12.Luna LinkBounds
open scoped Classical

theorem link_lower {h : Nat} (G : SimpleGraph (Fin h)) (A : Finset (Fin h))
    (ht : G.CliqueFree 3) (h2 : DiameterTwo G) (cap : ∀ v, G.degree v ≤ A.card)
    (ind : G.IsIndepSet A) (hk : A.card+3 ≤ h) :
    min (minThree h A.card) (2*h-5+(h-3-A.card)^2) ≤ G.edgeFinset.card := by
  by_cases minimum : ∀ v, 3 ≤ G.degree v
  · apply (min_le_left _ _).trans
    refine max_le (three_times G A ind minimum) ?_
    have bd := moment G h2 cap minimum
    have eq : 2*G.edgeFinset.card*(A.card+3) = G.edgeFinset.card*(2*(A.card+3)) := by
      rw [mul_comm 2 G.edgeFinset.card,mul_assoc]
    rw [eq] at bd
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(A.card+3)),Nat.succ_mul G.edgeFinset.card]
    omega
  push Not at minimum
  obtain ⟨v,low⟩ := minimum
  have reach := two_step_degree_bound G h2 cap v
  have two : G.degree v = 2 := by
    by_contra ne
    have p := Nat.mul_le_mul_right A.card (show G.degree v ≤ 1 by omega)
    rw [one_mul] at p
    omega
  obtain ⟨a,b,ab,row⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree v).trans two)
  have adj (z : Fin h) : G.Adj v z ↔ z=a ∨ z=b := by
    rw [←G.mem_neighborFinset,row,mem_insert,mem_singleton]
  exact (min_le_right _ _).trans (sharpened_two G ht h2 v a b ab adj (cap a) (cap b) hk)

theorem minLink_le {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (X : SharedRoot G v s) :
    minLink (G.degree v-bareDegree G v) X.I.card X.low ≤ X.link.edgeFinset.card := by
  unfold minLink
  split
  · next hk =>
    refine max_le (full_low_le X) ?_
    have h : G.degree v - bareDegree G v = markedDegree (labelOriginal G) v := by
      rw [marked_original_card,original_partition G v,Nat.add_sub_cancel_left]
    have k : X.I.card = X.A.card := by rw [X.image_eq,card_map]
    rw [h,k] at hk ⊢
    rw [X.iso.card_edgeFinset_eq]
    exact link_lower X.F X.A X.tri (diameter_two_of_maximal X.tri X.sat)
      (triangle_free_link_degrees X.F X.tri X.mx) X.ind hk
  · exact full_low_le X

#print axioms link_lower
#print axioms minLink_le
end Erdos151.Order67.G11.TwentyFour
