import Order67ThirteenHighTwelveNoPLargeConeBudget
import Order67ThirteenHighTwelveNoPLargeGradeCaps
import Order67ThirteenHighTwelveNoPLargeIsolation

/-! Without a mixed high edge, the exterior columns cannot supply a cone terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
private theorem no_p_three_exterior_columns_impossible
    {G : SimpleGraph (Fin 67)} {H S Z O : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 8 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hSH : S ⊆ H) (hOH : O ⊆ H) (hZS : Z ⊆ S \ H.filter (fun x => spokes G H x = 8))
    (hZ : 0 < Z.card) (hO : O.card = 3)
    (hδ : (∑ x ∈ S, (7 - spokes G H x)) = 0)
    (hCols : ∀ y ∈ O, S.filter (Bare G y) = Z) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp hZ
  obtain ⟨hxS,hxU⟩ := mem_sdiff.mp (hZS hx)
  have hxH := hSH hxS
  have hxSp := ctx.spokesCap x hxH
  have hxNo8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
  have hxDef := single_le_sum (s := S) (f := fun y => 7-spokes G H y) (fun _ _ => Nat.zero_le _) hxS
  rw [hδ] at hxDef
  have hx7 : spokes G H x = 7 := by omega
  have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
  have hbNe : bareDegree G x ≠ 10 := fun h =>
    rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP hCount hxH h hx7
  have hx9 : bareDegree G x ≤ 9 := by omega
  have hBare : O ⊆ H.filter (Bare G x) := fun y hy =>
    mem_filter.mpr ⟨hOH hy,flipBare (mem_filter.mp ((hCols y hy).symm ▸ hx)).2⟩
  have hHigh := card_le_card hBare
  change O.card ≤ bareContacts G H x at hHigh
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  omega

open Classical in
theorem rank_twelve_no_p_large_no_mixed_eight_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hCount : 8 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, spokes G H v ≠ 8 → ¬ G.Adj u v) : False := by
  apply rank_twelve_no_p_large_isolated_eight_spokes_impossible ctx hH hAlpha hCount
  intro u huH hu8 v hvH huv
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hUH : U ⊆ H := filter_subset _ _
  have hU13 : U.card ≤ 13 := (card_le_card hUH).trans_eq hH
  have hMiss (l : Fin 67) (hl : l ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v l :=
    fun h => (mem_filter.mp hl).2.2 ⟨v,huv.symm,h⟩
  obtain ⟨J,hJ,hJ12,_,_,hJ7,hRet⟩ := rank_twelve_no_p_large_cone_terminal ctx hH hAlpha hP hCount huH hu8 hvH hMiss
  let S := J ∩ H
  let Z := J ∩ X
  let O := X \ J
  let k := (J ∩ U).card
  let s := Z.card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let Y := (H \ J).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hBudget := rank_twelve_no_p_large_cone_terminal_budget ctx hH hAlpha hP huH hu8 hJ hJ12 hRet
  change U.card + 2 + δ + bareRemainingExcess G H J u + (∑ y ∈ Y, q y) ≤ 2 * k at hBudget
  have hC : s + k = 7 := by
    have hDisj : Disjoint Z (J ∩ U) := Finset.disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hy).2
    have he : Z ∪ (J ∩ U) = S := by
      change (J ∩ X) ∪ (J ∩ U) = S
      rw [← inter_union_distrib_left]
      change J ∩ ((H \ U) ∪ U) = J ∩ H
      rw [union_comm,union_sdiff_of_subset hUH]
    change Z.card + (J ∩ U).card = 7
    rw [← card_union_of_disjoint hDisj,he]
    exact hJ7
  have hO : O.card + s + U.card = 13 := by
    have hXO := card_sdiff_add_card_inter X J
    rw [inter_comm X J] at hXO
    have hX : X.card = 13 - U.card := by
      change (H \ U).card = _
      rw [card_sdiff_of_subset hUH,hH]
    change O.card + s = X.card at hXO
    omega
  have hOY : O ⊆ Y := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hyX).2 (he.symm ▸ huU),
      mem_sdiff.mpr ⟨(mem_sdiff.mp hyX).1,hyJ⟩⟩
  have hContacts (y : Fin 67) (hy : y ∈ O) : S.filter (Bare G y) ⊆ Z := by
    obtain ⟨hyX,_⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
    intro x hx
    obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
    have hxU : x ∉ U := fun h => hNoMixed x hxH (mem_filter.mp h).2 y hyH hy8 hyx.1.symm
    exact mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
  have hQ (y : Fin 67) (hy : y ∈ O) : 2 - s ≤ q y := by
    have h := card_le_card (hContacts y hy)
    have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    change bareContacts G S y ≤ s at h
    simp only [q,if_neg hyU,Nat.sub_zero]
    omega
  have hMass : O.card * (2-s) ≤ ∑ y ∈ Y, q y := by
    have h₁ := sum_le_sum (s := O) (f := fun _ => 2-s) (g := q) hQ
    rw [sum_const,smul_eq_mul] at h₁
    exact h₁.trans (sum_le_sum_of_subset_of_nonneg hOY (fun _ _ _ => Nat.zero_le _))
  change 8 ≤ U.card at hCount
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with hs | hs | hs
  · rw [hs] at hMass
    omega
  · rw [hs] at hMass
    omega
  · have hO3 : O.card = 3 := by omega
    have hδ : δ = 0 := by omega
    have hQ0 : (∑ y ∈ Y, q y) = 0 := by omega
    have hZ : Z ⊆ S \ U := fun _ h => mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩,
        (mem_sdiff.mp (mem_inter.mp h).2).2⟩
    refine no_p_three_exterior_columns_impossible ctx hH hAlpha hP hCount inter_subset_right
      (sdiff_subset.trans sdiff_subset) hZ (by change 0 < s; omega) hO3 hδ ?_
    intro y hy
    have hZero := single_le_sum (s := Y) (f := q) (fun _ _ => Nat.zero_le _) (hOY hy)
    rw [hQ0] at hZero
    have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    have hy2 : 2 ≤ bareContacts G S y := by
      simp only [q,if_neg hyU,Nat.sub_zero] at hZero
      omega
    exact eq_of_subset_of_card_le (hContacts y hy) (by change s ≤ bareContacts G S y; omega)

#print axioms rank_twelve_no_p_large_no_mixed_eight_spokes_impossible
end Erdos151.Order67
