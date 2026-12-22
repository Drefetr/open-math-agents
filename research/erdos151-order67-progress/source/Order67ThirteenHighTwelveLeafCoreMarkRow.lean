import Order67ThirteenHighTwelveLeafCoreWidths
import Order67ThirteenHighTwelveMarkedNineAnchors

/-! A marked bare row on the two-leaf face has exactly six selected highs and no low excess. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

theorem leaf_core_endpoint_raw {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H I) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) :
    e.raw + ((e.J ∩ H).filter (fun z => bareDegree G z ≤ 7)).card ≤
    5*e.J.card+3*e.width+((e.J ∩ H).filter (fun z => bareDegree G z = 9)).card := by
  have he (z : Fin 67) (hz : z ∈ e.J ∩ H) :
      bareDegree G z + (if bareDegree G z ≤ 7 then 1 else 0) ≤ 8+(if bareDegree G z=9 then 1 else 0) := by
    have hh := hCap z (mem_inter.mp hz).2
    split_ifs <;> omega
  have hs := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at hs
  simp only [sum_const,smul_eq_mul,mul_one] at hs
  have hr := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card+_ at hr
  have hp := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+(e.J ∩ H).card = e.J.card at hp
  change _ ≤ 5*e.J.card+3*(e.J ∩ H).card+_
  omega

theorem leaf_core_mark_terminal {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8) (e : Endpoint G H (bareRow G x))
    (hU : ((e.J ∩ H) \ e.marks).card ≤ 5) (hN : ((e.J ∩ H).filter (fun z => bareDegree G z=9)).card ≤ 4) :
    x ∉ e.J ∧ e.J.card = 11 ∧ e.width = 6 ∧ e.retainedLow x = 5 ∧ e.lowExcess = 0 ∧
      e.raw = 77 ∧ 1 ≤ e.markCount ∧
      (∀ z ∈ e.J ∩ H, 8 ≤ bareDegree G z) := by
  have hxg := marked_grade h x hx hx8
  have hCase := marked_row_grade_nine_anchors ctx hH ha hHigh h hCap hx hx8 e
  have hs := e.bare_row_bounds
  have hn := e.independent.card_le_indepNum.trans_eq ha
  have hxJ : x ∉ e.J := TwelveHighUpper.omitted_of_positive_low_contacts e.independent
    (show 0 < e.retainedLow x by omega)
  have hM : x ∈ e.marks := mem_filter.mpr ⟨hx,hx8⟩
  have hLe := card_le_card (show e.J ∩ e.marks ⊆ e.marks.erase x from fun z hz =>
    mem_erase.mpr ⟨fun he => hxJ (he ▸ (mem_inter.mp hz).1),(mem_inter.mp hz).2⟩)
  rw [card_erase_of_mem hM] at hLe
  change e.markCount ≤ e.marks.card-1 at hLe
  have hMc : e.marks.card = 3 := hm
  have hInt : (e.J ∩ H) ∩ e.marks = e.J ∩ e.marks := by ext z; simp [Endpoint.marks]
  have hWidth := card_sdiff_add_card_inter (e.J ∩ H) e.marks
  rw [hInt] at hWidth
  change ((e.J ∩ H) \ e.marks).card + e.markCount = e.width at hWidth
  have hRaw := leaf_core_endpoint_raw ctx e hCap
  have hFloor := e.raw_root_floor ctx hx hxJ
  have hR : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  have hp := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width = e.J.card at hp
  have h11 : e.J.card = 11 ∧ e.width = 6 := by
    rcases hCase with ⟨hn,hw,_⟩ | ⟨hn,_,_,_⟩
    · exact ⟨hn,hw⟩
    · have hf : e.floor = 84 := by simp [Endpoint.floor,hn]
      omega
  have hf : e.floor = 74 := by simp [Endpoint.floor,h11.1]
  have hZero : ((e.J ∩ H).filter (fun z => bareDegree G z ≤ 7)).card = 0 := by omega
  refine ⟨hxJ,h11.1,h11.2,by omega,by omega,by omega,by omega,?_⟩
  intro z hz
  by_contra! hLow
  have hpos : 0 < ((e.J ∩ H).filter (fun y => bareDegree G y ≤ 7)).card :=
    card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,by omega⟩⟩
  omega

#print axioms leaf_core_endpoint_raw
#print axioms leaf_core_mark_terminal
end Erdos151.Order67.AfterIsolation
