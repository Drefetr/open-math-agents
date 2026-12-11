import Order67ThirteenHighTwelveNoPEightMixedCrossings
import Order67ThirteenHighTwelveNoPEightMixedGrade
import Order67ThirteenHighTwelveNoPLargeNoMixed

/-! Exterior anchors cannot fill the mixed probe's columns without a bare mixed edge. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_has_bare_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8) :
    ∃ u ∈ H, spokes G H u = 8 ∧ ∃ p ∈ H, spokes G H p ≠ 8 ∧ Bare G u p := by
  by_contra! hn
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ : ∃ u ∈ H, spokes G H u = 8 ∧
      ∃ p ∈ H, spokes G H p ≠ 8 ∧ G.Adj u p := by
    by_contra! h
    exact rank_twelve_no_p_large_no_mixed_eight_spokes_impossible ctx hH hAlpha hP h8.ge h
  obtain ⟨K⟩ := EightMixedProbe.exists_probe ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let J := K.anchors
  let S := J ∩ H
  let T := J ∩ X
  let Y := X \ J
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hCross (y : Fin 67) (hy : y ∈ Y) : bareContacts G S y = bareContacts G T y := by
    obtain ⟨hyX,_⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    have h : S.filter (Bare G y) = T.filter (Bare G y) := by
      apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter_left (show X ⊆ H from sdiff_subset)))
      intro t ht
      obtain ⟨htS,hyt⟩ := mem_filter.mp ht
      obtain ⟨htJ,htH⟩ := mem_inter.mp htS
      have htU : t ∉ U := fun hh => hn t htH (mem_filter.mp hh).2 y hyH hy8 (flipBare hyt)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨htJ,mem_sdiff.mpr ⟨htH,htU⟩⟩,hyt⟩
    exact congrArg Finset.card h
  obtain ⟨hT,hLow⟩ := K.exterior_crossing_lower hH h8 huH hu8
  change T.card + k = 7 at hT
  change 6 ≤ ∑ y ∈ Y, bareContacts G S y at hLow
  rw [sum_congr rfl hCross,sum_bareContacts_comm Y T] at hLow
  have hBudget := K.budget
  dsimp only at hBudget
  change 10 + δ + _ + _ ≤ 2 * k at hBudget
  have hKUp : k ≤ 6 := K.count_upper
  have hCases : k = 5 ∨ k = 6 := by omega
  have hColumn (q : Fin 67) (hq : q ∈ T) : spokes G H q ≤ 7 ∧
      7 - spokes G H q ≤ δ ∧ bareContacts G Y q + spokes G H q ≤ bareDegree G q := by
    obtain ⟨hqJ,hqX⟩ := mem_inter.mp hq
    obtain ⟨hqH,hqU⟩ := mem_sdiff.mp hqX
    have hqSp := ctx.spokesCap q hqH
    have hq8 : spokes G H q ≠ 8 := fun h => hqU (mem_filter.mpr ⟨hqH,h⟩)
    have hqDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hqJ,hqH⟩)
    have hSub : Y ⊆ H := (show Y ⊆ X from sdiff_subset).trans (show X ⊆ H from sdiff_subset)
    have hCap := card_le_card (filter_subset_filter (Bare G q) hSub)
    change bareContacts G Y q ≤ bareContacts G H q at hCap
    obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) q
    exact ⟨by omega,hqDef,by omega⟩
  rcases hCases with h5 | h6
  · have hUpper : (∑ q ∈ T, bareContacts G Y q) ≤ ∑ _q ∈ T, (2 : ℕ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hLo,hDef,hCross⟩ := hColumn q hq
      have hqH := (mem_sdiff.mp (mem_inter.mp hq).2).1
      have hq7 : spokes G H q = 7 := by omega
      have hB := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hqH
      have hNo10 : bareDegree G q ≠ 10 := fun h =>
        rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP h8.ge hqH h hq7
      omega
    rw [sum_const,smul_eq_mul] at hUpper
    omega
  · have hUpper : (∑ q ∈ T, bareContacts G Y q) ≤ ∑ _q ∈ T, (5 : ℕ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hLo,hDef,hCross⟩ := hColumn q hq
      have hB := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 (mem_sdiff.mp (mem_inter.mp hq).2).1
      omega
    rw [sum_const,smul_eq_mul] at hUpper
    omega

#print axioms rank_twelve_no_p_eight_has_bare_mixed_edge
end Erdos151.Order67
