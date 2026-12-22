import Order67ThirteenHighTwelveNoPTenMixedBare
/-! A mixed probe excludes nonbare edges inside the eight-spoke set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_eight_edges_bare_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x p u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun t => spokes G H t = 8).card = 10)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hxp : G.Adj x p) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (hv8 : spokes G H v = 8) (huv : G.Adj u v) : Bare G u v := by
  by_contra hn
  have hu0 := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP huH hu8 hvH huv hn
  have hvn : ¬ Bare G v u := fun h => hn ⟨ h.1.symm,fun ⟨ q,hqu,hqv⟩ => h.2 ⟨ q,hqv,hqu⟩⟩
  have hv0 := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hvH hv8 huH huv.symm hvn
  have hxpBare := rank_twelve_no_p_ten_mixed_bare ctx hH hAlpha hP h10 hxH hx8 hpH hp8 hxp
  have hxu : x ≠ u := by
    intro he
    have hpF : p ∈ H.filter (Bare G u) := mem_filter.mpr ⟨ hpH,he ▸ hxpBare⟩
    have hh : 0 < bareContacts G H u := card_pos.mpr ⟨ p,hpF⟩
    omega
  have hxv : x ≠ v := by
    intro he
    have hpF : p ∈ H.filter (Bare G v) := mem_filter.mpr ⟨ hpH,he ▸ hxpBare⟩
    have hh : 0 < bareContacts G H v := card_pos.mpr ⟨ p,hpF⟩
    omega
  obtain ⟨ J,hJ,_,_,_,_,_,_,hCols⟩ :=
    rank_twelve_no_p_ten_mixed_probe ctx hH hAlpha hP h10 hxH hx8 hpH hp8 hxp
  let U := H.filter (fun t => spokes G H t = 8)
  have hContr (z : Fin 67) (hzH : z ∈ H) (hz8 : spokes G H z = 8)
      (hzx : z ≠ x) (hzJ : z ∉ J) (hz0 : bareContacts G H z = 0) : False := by
    have hh := hCols z (mem_erase.mpr ⟨ hzx,mem_sdiff.mpr ⟨ hzH,hzJ⟩⟩)
    have hzU : z ∈ U := mem_filter.mpr ⟨ hzH,hz8⟩
    change (if z ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) z at hh
    rw [if_pos hzU] at hh
    have hc := card_le_card (filter_subset_filter (Bare G z) (show J ∩ H ⊆ H from inter_subset_right))
    change bareContacts G (J ∩ H) z ≤ bareContacts G H z at hc
    omega
  by_cases huJ : u ∈ J
  · have hvJ : v ∉ J := fun h => hJ huJ h huv.ne huv
    exact hContr v hvH hv8 (Ne.symm hxv) hvJ hv0
  · exact hContr u huH hu8 (Ne.symm hxu) huJ hu0
#print axioms rank_twelve_no_p_ten_mixed_eight_edges_bare_round4
end Erdos151.Order67
