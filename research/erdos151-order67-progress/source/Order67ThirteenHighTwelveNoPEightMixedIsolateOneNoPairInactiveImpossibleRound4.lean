import Order67ThirteenHighTwelveNoPEightMixedIsolateOneNoPairProfilesRound4
import Order67ThirteenHighTwelveNoPEightMixedIsolateOneInactiveSingleRound4
/-! The no-pair profile with an inactive center is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)
open Classical in
theorem no_p_eight_one_isolate_no_pair_inactive_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI1 : (noPEightIsolates G H).card = 1) (hM0 : (noPEightPairMembers G H).card = 0) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := noPMixedLeaves G H
    let Z := X.filter (fun p => (F p).card = 0)
    Z.card = 1 → False := by
  intro U X F Z hZ1
  let D := X.filter (fun p => (F p).card = 2)
  have hProf := no_p_eight_one_isolate_no_pair_profiles_round4 ctx hH hAlpha hP h8 hI1 hM0
  change X.card = 5 ∧ Z.card ≤ 1 ∧ D.card = Z.card + 2 ∧
    (∀ p ∈ X, (F p).card ≤ 2) at hProf
  have hD3 : D.card = 3 := by omega
  have hDZ : Disjoint D Z := by
    apply Finset.disjoint_left.mpr
    intro t htD htZ
    have hd := (mem_filter.mp htD).2
    have hz := (mem_filter.mp htZ).2
    omega
  have hDZsub : D ∪ Z ⊆ X := by
    intro t ht
    rcases mem_union.mp ht with ht | ht <;> exact (mem_filter.mp ht).1
  let R := X \ (D ∪ Z)
  have hR1 : R.card = 1 := by
    change (X \ (D ∪ Z)).card = 1
    rw [card_sdiff_of_subset hDZsub,card_union_of_disjoint hDZ,hProf.1,hD3,hZ1]
  obtain ⟨z,hzZ⟩ := card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨w,hwR⟩ := card_pos.mp (by omega : 0 < R.card)
  have hzX := (mem_filter.mp hzZ).1
  have hz0 : (F z).card = 0 := (mem_filter.mp hzZ).2
  have hwX := (mem_sdiff.mp hwR).1
  have hwNot := (mem_sdiff.mp hwR).2
  have hwNotD : w ∉ D := fun h => hwNot (mem_union_left _ h)
  have hwNotZ : w ∉ Z := fun h => hwNot (mem_union_right _ h)
  have hwNot0 : (F w).card ≠ 0 := fun h => hwNotZ (mem_filter.mpr ⟨hwX,h⟩)
  have hwNot2 : (F w).card ≠ 2 := fun h => hwNotD (mem_filter.mpr ⟨hwX,h⟩)
  have hw1 : (F w).card = 1 := by have hh := hProf.2.2.2 w hwX; omega
  have hzw : z ≠ w := fun he => hwNotZ (he ▸ hzZ)
  have hwH := (mem_sdiff.mp hwX).1
  have hw8 : spokes G H w ≠ 8 := fun he => (mem_sdiff.mp hwX).2 (mem_filter.mpr ⟨hwH,he⟩)
  have hzH := (mem_sdiff.mp hzX).1
  have hz8 : spokes G H z ≠ 8 := fun he => (mem_sdiff.mp hzX).2 (mem_filter.mpr ⟨hzH,he⟩)
  have hAll (d : Fin 67) (hdD : d ∈ D) : Bare G w d := by
    have hdX := (mem_filter.mp hdD).1
    have hd2 : (F d).card = 2 := (mem_filter.mp hdD).2
    have hdz : d ≠ z := fun he => by subst d; omega
    have hdw : d ≠ w := fun he => hwNotD (he ▸ hdD)
    have hdH := (mem_sdiff.mp hdX).1
    have hd8 : spokes G H d ≠ 8 := fun he => (mem_sdiff.mp hdX).2 (mem_filter.mpr ⟨hdH,he⟩)
    obtain ⟨x,hxF⟩ := card_pos.mp (by omega : 0 < (F d).card)
    have hxU := (mem_filter.mp hxF).1
    have hxH := (mem_filter.mp hxU).1
    have hx8 := (mem_filter.mp hxU).2
    have hxd := flipBare (mem_filter.mp hxF).2
    obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 hxH hx8 hdH hd8 hxd.1
    have hd6 := ((K.one_isolate_leaf_grade_round4 ctx hH hAlpha hP h8 hxH hx8 hdH hd8 hxd hI1).2 hd2).2.2.2
    have hh := K.one_isolate_inactive_forces_single_edge_round4 ctx hH hAlpha hP h8
      hxH hx8 hdH hd8 hxd hI1 hzH hz8 (Ne.symm hdz) hwH hw8 (Ne.symm hdw) (Ne.symm hzw) hz0 hw1 hd6
    exact hh.2.2
  obtain ⟨a,haF⟩ := card_pos.mp (by omega : 0 < (F w).card)
  have haU := (mem_filter.mp haF).1
  have haH := (mem_filter.mp haU).1
  have ha8 := (mem_filter.mp haU).2
  have hwa := (mem_filter.mp haF).2
  have haNotD : a ∉ D := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 haU
  have hzNotD : z ∉ D := fun h => by have hh := (mem_filter.mp h).2; omega
  have hza : z ≠ a := fun he => (mem_sdiff.mp hzX).2 (he ▸ haU)
  have hFour : (insert a D).card = 4 := by rw [card_insert_of_notMem haNotD,hD3]
  have hFourSub : insert a D ⊆ H.filter (Bare G w) := by
    intro t ht
    rcases mem_insert.mp ht with he | ht
    · subst t; exact mem_filter.mpr ⟨haH,hwa⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,hAll t ht⟩
  have hFourContact := card_le_card hFourSub
  rw [hFour] at hFourContact
  change 4 ≤ bareContacts G H w at hFourContact
  have hGrade := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hwH
  obtain ⟨hAdd,hCut⟩ := bare_row_cut (G := G) (H := H) w
  have hw6 : spokes G H w ≤ 6 := by omega
  obtain ⟨Kw⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 haH ha8 hwH hw8 (flipBare hwa).1
  obtain ⟨hw6',hzwBare⟩ := Kw.one_isolate_inactive_center_forces_edge_round4 ctx hH hAlpha hP h8
    haH ha8 hwH hw8 (flipBare hwa) hI1 hzH hz8 hzw hz0 hw6
  have hzNotFour : z ∉ insert a D := by simp [hza,hzNotD]
  have hFive : (insert z (insert a D)).card = 5 := by rw [card_insert_of_notMem hzNotFour,hFour]
  have hFiveSub : insert z (insert a D) ⊆ H.filter (Bare G w) := by
    intro t ht
    rcases mem_insert.mp ht with he | ht
    · subst t; exact mem_filter.mpr ⟨hzH,flipBare hzwBare⟩
    · exact hFourSub ht
  have hFiveContact := card_le_card hFiveSub
  rw [hFive] at hFiveContact
  change 5 ≤ bareContacts G H w at hFiveContact
  omega
#print axioms no_p_eight_one_isolate_no_pair_inactive_impossible_round4
end Erdos151.Order67
