import Order67G11ElevenRootCollision
import Order67G11ElevenRootSmallMiss

/-! Transport the three disjoint contributions to outsider degrees
to the same numbering used in the anchor obligations. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.View
open Finset SimpleGraph G12 ZeroCover Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical

variable {n : Nat} {G : SimpleGraph (Fin 67)} {x : Fin 67} {p : Fin n ↪ Fin 67}
    (H : View G x p)

include H

theorem covered (spare : Spare G)
    (small : (∑ z ∈ outsiderSet G x, contactLambda2 G x z) < 150) (i : Fin n) :
    ∃ a ∈ S G x, (physical G x p).belongs a i = true := by
  have meet : ∃ a, G.Adj x a ∧ G.Adj (p i) a := by
    by_contra none
    exact small.not_ge (undominated H.h4 H.cap spare H.pure H.d (mem_filter.mp (H.hz i)).1 none)
  obtain ⟨a,xa,ia⟩ := meet
  exact ⟨a,(G.mem_neighborFinset _ _).mpr xa,
    decide_eq_true (show p i ∈ J G x a from mem_filter.mpr ⟨H.hz i,ia.symm⟩)⟩

theorem node_card (y : Fin 67) :
    ((physical G x p).nodes y).length = ∑ i, if G.Adj y (p i) then 1 else 0 := by
  have nd : ((physical G x p).nodes y).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange _)
  have eq : ((physical G x p).nodes y).toFinset = univ.filter (fun i => G.Adj y (p i)) := by
    ext i
    simp only [List.mem_toFinset,Data.nodes_iff,physical,decide_eq_true_eq,J,
      mem_filter,H.hz,mem_univ,true_and]
  rw [← List.toFinset_card_of_nodup nd,eq,card_filter]

theorem degree_inside (i : Fin n) :
    (univ.filter fun j => drawn G p i j).card ≤ rZ G x (p i) := by
  have sub : (univ.filter fun j => drawn G p i j).map p ⊆ (Z G x).filter (G.Adj (p i)) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨H.hz j,(drawn_iff _ _ _ _).mp (mem_filter.mp hj).2⟩
  simpa only [card_map,rZ] using card_le_card sub

theorem capacity :
    (∑ y ∈ S G x, (((physical G x p).nodes y).length + debit G x p y)) +
      (∑ i, (univ.filter fun j => drawn G p i j).card) ≤ 13*n := by
  have individual (i) (_hi : i ∈ univ) :
      (∑ y ∈ S G x, ((if G.Adj y (p i) then 1 else 0) + hits G x y (p i))) +
        (univ.filter fun j => drawn G p i j).card ≤ 13 := by
    rw [sum_add_distrib,← card_filter]
    have hi := group_capacity H.h4 H.cap x (p i)
    have inside := H.degree_inside i
    unfold A at hi
    unfold hits
    omega
  have all := sum_le_sum individual
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm, sum_add_distrib,sum_comm] at all
  simpa only [H.node_card,debit,sum_add_distrib] using all

#print axioms capacity
#print axioms covered
end Erdos151.Order67.G11.PureAnchor.Eleven.View
