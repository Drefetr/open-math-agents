import Order67ThirteenHighElevenZeroUniqueThreeNoAColumns
import Order67ThirteenHighElevenZeroUniqueThreeExteriorNoD

/-! In the no-A, no-ten old row, an exterior ten-six probe cannot retain its old high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A_no_old_ten_no_exterior_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hNoTen : ∀ x ∈ H.filter (Bare G p), bareDegree G x ≠ 10)
    (hw : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10) :
    spokes G H w ≠ 6 := by
  intro hw6
  let S := H.filter (Bare G p)
  have hCol := rank_eleven_zero_unique_three_no_old_A_columns
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA w hw
  have hTwo : (S.filter (Bare G w)).card = 2 := hCol
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (S.filter (Bare G w)).card by omega)
  obtain ⟨hsS,hws⟩ := mem_filter.mp hs
  obtain ⟨hsH,hps⟩ := mem_filter.mp hsS
  have hwH := (mem_sdiff.mp hw).1
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hw).2 (h ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨x,hxs,hxp⟩ => hps.2 ⟨x,hxp,hxs⟩⟩
  have hsw : Bare G s w := ⟨hws.1.symm,fun ⟨x,hxs,hxw⟩ => hws.2 ⟨x,hxw,hxs⟩⟩
  have hSub : ({w,p} : Finset (Fin 67)) ⊆ H.filter (Bare G s) :=
    insert_subset (mem_filter.mpr ⟨hwH,hsw⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hpH,hsp⟩))
  have hAtS := card_le_card hSub
  rw [card_pair hwp] at hAtS
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) s
  rw [hRow] at hCut
  change (H.filter (Bare G s)).card + spokes G H s = bareDegree G s at hCut
  obtain ⟨_,_,hTypesS⟩ := rank_eleven_zero_unique_three_no_old_A_profile
    c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA
  have hT : bareDegree G s = 9 ∧ spokes G H s = 6 := by
    rcases hTypesS s hsS with h | h | h
    · omega
    · exact h
    · exact (hNoTen s hsS h.1).elim
  obtain ⟨J,_,_,_,_,_,hTypes,hKeep,_⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotP hwH hw10 hw6
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  rw [hEmpty,sdiff_empty] at hTypes
  have hsJ := hKeep (mem_filter.mpr ⟨hsH,hws⟩)
  rcases hTypes s (mem_inter.mpr ⟨hsJ,hsH⟩) with h | h <;> omega

#print axioms rank_eleven_zero_unique_three_no_old_A_no_old_ten_no_exterior_D

open Classical in
theorem rank_eleven_zero_unique_three_no_old_A_no_exterior_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ H.filter (Bare G p), bareDegree G x = 9 → spokes G H x ≠ 7)
    (hw : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10) :
    spokes G H w ≠ 6 := by
  by_cases hOldTen : ∃ s ∈ H.filter (Bare G p), bareDegree G s = 10
  · obtain ⟨s,hs,hs10⟩ := hOldTen
    have hInd := (rank_eleven_zero_unique_three_old_ten_full_exterior
      c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10).2.2
    exact rank_eleven_zero_unique_hub_independent_exterior_no_D
      c hH hAlpha hZero hpH hp11 hUnique hInd hw hw10
  · exact rank_eleven_zero_unique_three_no_old_A_no_old_ten_no_exterior_D
      c hH hAlpha hZero hpH hp11 hp3 hUnique hNoA (fun s hs hb => hOldTen ⟨s,hs,hb⟩) hw hw10

#print axioms rank_eleven_zero_unique_three_no_old_A_no_exterior_D
end Erdos151.Order67
