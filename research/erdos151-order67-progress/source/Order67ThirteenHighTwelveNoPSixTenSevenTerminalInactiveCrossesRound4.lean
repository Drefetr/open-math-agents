import Order67ThirteenHighTwelveNoPSixTenSevenTerminalCrossesRound4

/-! An omitted inactive high is bare-adjacent to both selected nonmarks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_inactive_crosses_both_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v p q z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvJ : v ∉ J)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hR : 5 ≤ bareContacts G (J \ H) v)
    (hq : q ∈ J ∩ H) (hq6 : spokes G H q = 6) (hpq : p ≠ q)
    (hPair : (J ∩ H) \ (J ∩ H.filter (fun y => spokes G H y = 8)) = {p,q})
    (hz : z ∈ (H \ J).erase v) (hzNot : z ∉ H.filter (fun y => spokes G H y = 8))
    (hzZero : bareContacts G (H.filter (fun y => spokes G H y = 8)) z = 0) :
    Bare G z p ∧ Bare G z q := by
  let U := H.filter fun y => spokes G H y = 8
  let S := (J ∩ H).filter (Bare G z)
  have hCross := rank_twelve_no_p_six_ten_seven_terminal_crosses_nonmarks_round4
    ctx hH hAlpha hP h6 hJ hLocal hJ12 hvH hv7 hvJ hK5 hR hq hq6 z hz hzNot
  change 2 ≤ S.card at hCross
  have hSub : S ⊆ ({p,q} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxS,hzx⟩ := mem_filter.mp hx
    have hxNotU : x ∉ U := by
      intro hxU
      have hh : 0 < bareContacts G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hzx⟩⟩
      change bareContacts G U z = 0 at hzZero
      omega
    have hxE : x ∈ (J ∩ H) \ (J ∩ U) :=
      mem_sdiff.mpr ⟨hxS,fun hh => hxNotU (mem_inter.mp hh).2⟩
    change (J ∩ H) \ (J ∩ U) = {p,q} at hPair
    exact hPair ▸ hxE
  have hEq : S = {p,q} := by
    apply eq_of_subset_of_card_le hSub
    have hh : ({p,q} : Finset (Fin 67)).card = 2 := by simp [hpq]
    omega
  have hpS : p ∈ S := hEq.symm ▸ (mem_insert_self p {q})
  have hqS : q ∈ S := hEq.symm ▸ (mem_insert_of_mem (mem_singleton_self q))
  exact ⟨(mem_filter.mp hpS).2,(mem_filter.mp hqS).2⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_inactive_crosses_both_round4
end Erdos151.Order67
