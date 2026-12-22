import Order67ThirteenHighTwelveNoPNineMixedWitness
import Order67ThirteenHighTwelveNoPNineMixedLabels

/-! A mixed triangle with one eight-spoke high forces saturated exterior rows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem nine_mixed_triangle_uses_one_unit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hwH : w ∈ H) (hw8 : spokes G H w ≠ 8) (hup : G.Adj u p) (huw : G.Adj u w) (hpw : G.Adj p w) :
    spokes G H w = 7 ∧ bareDegree G w ≤ 9 ∧
      2 ≤ bareContacts G (H.filter (fun x => spokes G H x = 8)) p := by
  let U := H.filter fun x => spokes G H x = 8
  have hNoWP : ¬ Bare G w p := fun h => h.2 ⟨u,huw,hup⟩
  have hZeroU := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP huH hu8 hwH huw
    (fun h => h.2 ⟨p,hup.symm,hpw⟩)
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  have hwO := K.omitted_column_of_adjacent_exterior hwH huw.ne.symm hpw.symm
  have hwL := K.shortage_le_one hwO
  simp only [nineMixedShortage,if_neg hw8] at hwL
  have hwLeaf : 1 ≤ bareContacts G U w := K.exterior_has_leaves_of_crossings (by omega) hNoWP
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (U.filter (Bare G w)).card from hwLeaf)
  obtain ⟨htU,hwt⟩ := mem_filter.mp ht
  obtain ⟨htH,ht8⟩ := mem_filter.mp htU
  obtain ⟨L⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hwH hw8 hwt.1.symm
  have hut : u ≠ t := fun h => by
    have huw' : Bare G u w := h.symm ▸ flipBare hwt
    have hPos : 0 < bareContacts G H u := card_pos.mpr ⟨w,mem_filter.mpr ⟨hwH,huw'⟩⟩
    omega
  have huO := L.omitted_column_of_adjacent_exterior huH hut huw
  have ⟨hw7,_,hFull⟩ := L.shortage_consumes_budget huO (L.zero_high_contacts_short hZeroU)
  have hwSp := (L.exterior_grade_cap ctx hH hAlpha hP h9 hwH hw8).2
  have hpNeT : p ≠ t := fun h => hp8 (h.symm ▸ ht8)
  have hpO := L.omitted_column_of_adjacent_exterior hpH hpNeT hpw
  have hpFull := hFull p hpO hup.ne.symm
  simp only [nineMixedShortage,if_neg hp8] at hpFull
  exact ⟨by omega,by omega,L.exterior_has_leaves_of_crossings (by omega) (fun h => hNoWP (flipBare h))⟩

open Classical in
theorem rank_twelve_no_p_nine_two_exterior_triangle_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hwH : w ∈ H) (hw8 : spokes G H w ≠ 8) (hup : G.Adj u p) (huw : G.Adj u w) (hpw : G.Adj p w) :
    let U := H.filter fun x => spokes G H x = 8
    H.filter (Bare G p) = U.filter (Bare G p) ∧
      H.filter (Bare G w) = U.filter (Bare G w) ∧
      bareDegree G p = 9 ∧ bareDegree G w = 9 ∧ spokes G H p = 7 ∧ spokes G H w = 7 := by
  intro U
  obtain ⟨hw7,hw9,hpTwo⟩ := nine_mixed_triangle_uses_one_unit ctx hH hAlpha hP h9 huH hu8 hpH hp8 hwH hw8 hup huw hpw
  obtain ⟨hp7,hp9,hwTwo⟩ := nine_mixed_triangle_uses_one_unit ctx hH hAlpha hP h9 huH hu8 hwH hw8 hpH hp8 huw hup hpw.symm
  have hRow (x : Fin 67) (hx7 : spokes G H x = 7) (hx9 : bareDegree G x ≤ 9)
      (hTwo : 2 ≤ bareContacts G U x) : H.filter (Bare G x) = U.filter (Bare G x) ∧ bareDegree G x = 9 := by
    have hSub := filter_subset_filter (Bare G x) (show U ⊆ H from filter_subset _ _)
    have hCap := card_le_card hSub
    change bareContacts G U x ≤ bareContacts G H x at hCap
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
    exact ⟨(eq_of_subset_of_card_le hSub (show bareContacts G H x ≤ bareContacts G U x from by omega)).symm,by omega⟩
  obtain ⟨hpRow,hpB⟩ := hRow p hp7 hp9 hpTwo
  obtain ⟨hwRow,hwB⟩ := hRow w hw7 hw9 hwTwo
  exact ⟨hpRow,hwRow,hpB,hwB,hp7,hw7⟩

#print axioms rank_twelve_no_p_nine_two_exterior_triangle_rows
end Erdos151.Order67
