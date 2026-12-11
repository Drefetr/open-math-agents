import Order67ThirteenHighTwelveNoPTenMixedHighStructureRound4
import Order67ThirteenHighTwelveNoPTenMixedTerminalSaturatedRound4
/-! Every eight-spoke high is pure, grade nine, and has one high bare neighbour. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes bare_grade_spoke_split)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_eights_regular_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    ∀ u ∈ H.filter (fun x => spokes G H x = 8),
      bareDegree G u = 9 ∧ bareContacts G H u = 1 ∧ PureAt G u := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  change X.card = 3 ∧ _ at hStruct
  obtain ⟨ p,hpX⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨ hp7,hp9,hp2,x,hxU,hxp⟩ := hStruct.2.1 p hpX
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨ hpH,he⟩)
  have hxH := (mem_filter.mp hxU).1
  have hx8 := (mem_filter.mp hxU).2
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hCols,hRaw,hAll9,hNoEx⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_saturated_round4 ctx hH hAlpha hP h10 hxH hx8 hpH hp8 hxp.1
  intro u huU
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  let B := H.filter (Bare G u)
  have hB1 : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    have hqH := (mem_filter.mp hq).1
    have huq := (mem_filter.mp hq).2
    have hrH := (mem_filter.mp hr).1
    have hur := (mem_filter.mp hr).2
    exact ((hStruct.2.2 u huU q hqH huq.1).2 r hrH hur.1).symm
  have hBpos : 0 < B.card := by
    by_contra hn
    have hB0 : B.card = 0 := by omega
    by_cases hux : u = x
    · subst u
      have hpB : p ∈ B := mem_filter.mpr ⟨ hpH,hxp⟩
      have hh : 0 < B.card := card_pos.mpr ⟨ p,hpB⟩
      omega
    by_cases huJ : u ∈ J
    · have huS : u ∈ J ∩ H := mem_inter.mpr ⟨ huJ,huH⟩
      have h9 := hAll9 u huS
      have hs := bare_grade_spoke_split (G := G) (H := H) u
      change bareDegree G u = spokes G H u + B.card at hs
      omega
    · have hh := hCols u (mem_erase.mpr ⟨ hux,mem_sdiff.mpr ⟨ huH,huJ⟩⟩)
      change (if u ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) u at hh
      rw [if_pos huU] at hh
      have hc := card_le_card (filter_subset_filter (Bare G u) (show J ∩ H ⊆ H from inter_subset_right))
      change bareContacts G (J ∩ H) u ≤ B.card at hc
      omega
  have hBone : B.card = 1 := by omega
  have hGrade : bareDegree G u = 9 := by
    have hs := bare_grade_spoke_split (G := G) (H := H) u
    change bareDegree G u = spokes G H u + B.card at hs
    omega
  have hPure : PureAt G u := by
    intro t hut
    by_cases htH : t ∈ H
    · exact (hStruct.2.2 u huU t htH hut).1
    · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hu8 htH hut
  exact ⟨ hGrade,hBone,hPure⟩
#print axioms rank_twelve_no_p_ten_mixed_eights_regular_round4
end Erdos151.Order67
