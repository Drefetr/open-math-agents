import Order67ThirteenHighTwelveNoPSixSevenSpokeTwoNeighborsRound4

/-! A high whose only high bare neighbors are p and q needs both selected for two crossings. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_twelve_no_p_six_two_high_neighbors_crossing_selects_both_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {z p q : Fin 67}
    (hpq : p ≠ q) (hRow : H.filter (Bare G z) = {p,q})
    (hCross : 2 ≤ bareContacts G (J ∩ H) z) : p ∈ J ∧ q ∈ J := by
  let S := (J ∩ H).filter (Bare G z)
  have hSub : S ⊆ ({p,q} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxJH,hzx⟩ := mem_filter.mp hx
    have hxH : x ∈ H.filter (Bare G z) := mem_filter.mpr ⟨(mem_inter.mp hxJH).2,hzx⟩
    exact hRow ▸ hxH
  have hEq : S = {p,q} := by
    apply eq_of_subset_of_card_le hSub
    have hh : ({p,q} : Finset (Fin 67)).card = 2 := by simp [hpq]
    change 2 ≤ S.card at hCross
    omega
  have hpS : p ∈ S := hEq.symm ▸ mem_insert_self p {q}
  have hqS : q ∈ S := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self q)
  exact ⟨(mem_inter.mp (mem_filter.mp hpS).1).1,(mem_inter.mp (mem_filter.mp hqS).1).1⟩

#print axioms rank_twelve_no_p_six_two_high_neighbors_crossing_selects_both_round4
end Erdos151.Order67
