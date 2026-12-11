import Order67ThirteenHighTwelveNoPEightMixedIsolateTwoProfileRound4
/-! With one isolate, each mixed center has at most two leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem EightMixedProbe.one_isolate_leaf_grade_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) (hI1 : (noPEightIsolates G H).card = 1) :
    (noPMixedLeaves G H p).card ≤ 2 ∧
      ((noPMixedLeaves G H p).card = 2 →
        (K.anchors ∩ noPEightIsolates G H).card = 1 ∧
        bareDegree G p = 10 ∧ 5 ≤ spokes G H p ∧ spokes G H p ≤ 6) := by
  let U := H.filter (fun x => spokes G H x = 8)
  let I := noPEightIsolates G H
  let J := K.anchors
  let L := noPMixedLeaves G H p
  obtain ⟨_,hPositive,_⟩ := K.isolate_count_and_two_profile_round4 ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  have hJ6 : (J ∩ U).card = 6 := hPositive (by omega)
  have hU2 : (U \ J).card = 2 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change U.card = 8 at h8
    omega
  have hLSub : L ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    have hxJ : x ∉ J := fun hxJ => K.indep K.center_selected hxJ hpx.1.ne hpx.1
    exact mem_sdiff.mpr ⟨hxU,hxJ⟩
  have hLe : L.card ≤ 2 := by
    have hh := card_le_card hLSub
    omega
  refine ⟨hLe,?_⟩
  intro hL2
  change L.card = 2 at hL2
  change I.card = 1 at hI1
  have hEq : L = U \ J := eq_of_subset_of_card_le hLSub (by omega)
  obtain ⟨z,hzI⟩ := card_pos.mp (by omega : 0 < I.card)
  have hzU := (mem_filter.mp hzI).1
  have hz0 := (mem_filter.mp hzI).2
  have hzJ : z ∈ J := by
    by_contra hzJ
    have hzL : z ∈ L := hEq.symm ▸ mem_sdiff.mpr ⟨hzU,hzJ⟩
    have hpz := (mem_filter.mp hzL).2
    have hh : 0 < bareContacts G H z := card_pos.mpr ⟨p,mem_filter.mpr ⟨hpH,flipBare hpz⟩⟩
    omega
  have hSelected : (J ∩ I).card = 1 := by
    have hPos : 0 < (J ∩ I).card := card_pos.mpr ⟨z,mem_inter.mpr ⟨hzJ,hzI⟩⟩
    have hh := card_le_card (show J ∩ I ⊆ I from inter_subset_right)
    omega
  have hGrade := K.selected_isolates_by_center_grade ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  change (J ∩ I).card ≤ bareDegree G p - 9 at hGrade
  have hBound := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
  have hp10 : bareDegree G p = 10 := by omega
  have hpNot7 : spokes G H p ≠ 7 := fun he =>
    rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hpH hp10 he
  have hpSp := ctx.spokesCap p hpH
  have hpLo := K.center_spokes_at_least_five hpH
  have hpHi : spokes G H p ≤ 6 := by omega
  exact ⟨hSelected,hp10,hpLo,hpHi⟩
#print axioms EightMixedProbe.one_isolate_leaf_grade_round4
end Erdos151.Order67
