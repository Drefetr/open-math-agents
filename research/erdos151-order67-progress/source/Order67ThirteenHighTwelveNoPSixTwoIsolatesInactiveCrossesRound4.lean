import Order67ThirteenHighTwelveNoPSixTwoIsolatesTerminalCrossingsRound4

/-! An omitted inactive center meets both nonmarked anchors at a two-isolate terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_two_isolates_inactive_crosses_both_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v p q z : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hTwo : (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card = 2)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ12 : J.card = 12)
    (hvJ : v ∈ J) (hWidth : (J ∩ H).card = 7) (hR : bareContacts G (J \ H) u = 5)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤ 2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hpq : p ≠ q) (hPair : (J ∩ H) \ (J ∩ H.filter (fun y => spokes G H y = 8)) = {p,q})
    (hz : z ∈ (H \ J).erase u) (hzNot : z ∉ H.filter (fun y => spokes G H y = 8))
    (hzZero : bareContacts G (H.filter (fun y => spokes G H y = 8)) z = 0) :
    Bare G z p ∧ Bare G z q := by
  let U := H.filter fun y => spokes G H y = 8
  let S := (J ∩ H).filter (Bare G z)
  have hSat := rank_twelve_no_p_six_two_isolates_terminal_crossings_round4
    ctx hH hAlpha hP h6 hTwo huH hu8 hvH huv hJ hLocal hJ12 hvJ hWidth hR hK5 hD
  have hCross := hSat.2.2 z hz hzNot
  change 2 ≤ S.card at hCross
  have hSub : S ⊆ ({p,q} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxS,hzx⟩ := mem_filter.mp hx
    have hxNotU : x ∉ U := by
      intro hxU
      have hh : 0 < bareContacts G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hzx⟩⟩
      change bareContacts G U z = 0 at hzZero
      omega
    have hxE : x ∈ (J ∩ H) \ (J ∩ U) := mem_sdiff.mpr ⟨hxS,fun hh => hxNotU (mem_inter.mp hh).2⟩
    change (J ∩ H) \ (J ∩ U) = {p,q} at hPair
    exact hPair ▸ hxE
  have hEq : S = {p,q} := by
    apply eq_of_subset_of_card_le hSub
    have hh : ({p,q} : Finset (Fin 67)).card = 2 := by simp [hpq]
    omega
  have hpS : p ∈ S := hEq.symm ▸ (mem_insert_self p {q})
  have hqS : q ∈ S := hEq.symm ▸ (mem_insert_of_mem (mem_singleton_self q))
  exact ⟨(mem_filter.mp hpS).2,(mem_filter.mp hqS).2⟩

#print axioms rank_twelve_no_p_six_two_isolates_inactive_crosses_both_round4
end Erdos151.Order67
