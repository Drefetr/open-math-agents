import Order67ThirteenHighTwelveSeventeenFortyOnePartition
import Order67TenAnchorResidueBudget

/-! Exactly six edges join the three degree-four vertices to the fourteen exterior vertices. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical
variable {B : SimpleGraph (Fin 17)}

noncomputable def exterior (B : SimpleGraph (Fin 17)) := univ \ degreeFour B
noncomputable def lowContacts (B : SimpleGraph (Fin 17)) (x : Fin 17) := ((degreeFour B).filter (B.Adj x)).card

theorem low_two_exterior_neighbors (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    {z : Fin 17} (hz : z ∈ degreeFour B) : ((exterior B).filter (B.Adj z)).card = 2 := by
  have hL := h.forty_one_low_triangle he
  have hEq : (degreeFour B).filter (B.Adj z) = (degreeFour B).erase z := by
    ext t
    exact ⟨fun ht => mem_erase.mpr ⟨(mem_filter.mp ht).2.ne.symm,(mem_filter.mp ht).1⟩,
      fun ht => mem_filter.mpr ⟨(mem_erase.mp ht).2,hL.1 hz (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm⟩⟩
  have hPart : (exterior B).filter (B.Adj z) ∪ (degreeFour B).filter (B.Adj z) = B.neighborFinset z := by
    ext t
    simp only [exterior,mem_union,mem_filter,mem_sdiff,mem_univ,true_and,mem_neighborFinset]
    tauto
  have hDis : Disjoint ((exterior B).filter (B.Adj z)) ((degreeFour B).filter (B.Adj z)) :=
    disjoint_left.mpr fun t ha hb => (mem_sdiff.mp (mem_filter.mp ha).1).2 (mem_filter.mp hb).1
  have hCount := congrArg Finset.card hPart
  rw [card_union_of_disjoint hDis,hEq,card_erase_of_mem hz,hL.2,B.card_neighborFinset_eq_degree,
    (mem_filter.mp hz).2] at hCount
  omega

theorem exterior_low_contacts_at_most_two (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41)
    (x : Fin 17) : lowContacts B x ≤ 2 := by
  by_contra! h3
  have ht := h.forty_one_low_triangle he
  have hAll := eq_of_subset_of_card_le (filter_subset (B.Adj x) (degreeFour B))
    (by change (degreeFour B).card ≤ lowContacts B x; rw [ht.2]; omega)
  exact h.fourFree _ (ht.insert (fun z hz => (mem_filter.mp (hAll.symm ▸ hz)).2))

theorem exterior_counts (h : SafeFiveSeventeen B) (he : B.edgeFinset.card = 41) :
    let E := exterior B
    let Z := E.filter (fun x => lowContacts B x = 0)
    let K := E.filter (fun x => lowContacts B x = 2)
    E.card = 14 ∧ (∑ x ∈ E, lowContacts B x) = 6 ∧ Z.card = 8+K.card ∧ K.card ≤ 3 := by
  intro E Z K
  have ht := h.forty_one_low_triangle he
  have hE : E.card = 14 := by simp [E,exterior,card_sdiff_of_subset (subset_univ _),ht.2]
  have hSum := sum_induced_cross_contacts_comm (G := B) (degreeFour B) E
  change (∑ x ∈ E, lowContacts B x) = _ at hSum
  rw [sum_congr rfl (fun z hz => h.low_two_exterior_neighbors he hz),sum_const,ht.2] at hSum
  have hS : (∑ x ∈ E, lowContacts B x) = 6 := hSum
  have hid := sum_congr (s₁ := E) rfl (fun x _ => show lowContacts B x +
    (if lowContacts B x = 0 then 1 else 0) = 1 + (if lowContacts B x = 2 then 1 else 0) from by
      have := h.exterior_low_contacts_at_most_two he x
      split <;> split <;> omega)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hid
  change _ + Z.card = E.card + K.card at hid
  have hK := sum_le_sum_of_subset_of_nonneg (f := lowContacts B)
    (show K ⊆ E from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_congr rfl (fun z (hz : z ∈ K) => (mem_filter.mp hz).2),sum_const,smul_eq_mul] at hK
  exact ⟨hE,hS,by omega,by omega⟩

#print axioms low_two_exterior_neighbors
#print axioms exterior_low_contacts_at_most_two
#print axioms exterior_counts
end Erdos151.Order67.SafeFiveSeventeen
