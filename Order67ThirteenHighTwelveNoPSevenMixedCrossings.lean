import Order67ThirteenHighTwelveNoPSevenMixedGrade
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! A seven-mark cone cannot fill its exterior columns using exterior edges alone. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (sum_outside_contacts)

open Classical in
theorem rank_twelve_no_p_seven_cone_needs_mixed_bare_edge
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hJ : G.IsIndepSet J)
    (hJ12 : J.card = 12) (hJ7 : (J ∩ H).card = 7) (hRet : bareContacts G (J \ H) u = 5) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    ∃ x ∈ X, ∃ y ∈ U, Bare G x y := by
  intro U X
  by_contra! hNo
  let S := J ∩ H
  let T := J ∩ X
  let Y := X \ J
  let O := (H \ J).erase u
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let d (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hU,hH,show U.card = 7 from h7]
  have hT : S \ U = T := by
    ext x
    simp only [S,T,X,mem_inter,mem_sdiff,and_assoc]
  have hUsel : S ∩ U = J ∩ U := by
    ext x
    simp only [S,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
  have hW := card_sdiff_add_card_inter S U
  rw [hT,hUsel,show S.card = 7 from hJ7] at hW
  change T.card + k = 7 at hW
  have hY := card_sdiff_add_card_inter X J
  rw [inter_comm,hX6] at hY
  change Y.card + T.card = 6 at hY
  have hYO : Y ⊆ O := by
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    exact mem_erase.mpr ⟨fun h => hyU (h.symm ▸ mem_filter.mpr ⟨huH,hu8⟩),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hDef := sum_le_sum_of_subset_of_nonneg (f := d) hYO (fun _ _ _ => Nat.zero_le _)
  have hBud := rank_twelve_no_p_large_cone_terminal_budget ctx hH hAlpha hP huH hu8 hJ hJ12 hRet
  change U.card + 2 + δ + _ + (∑ y ∈ O, d y) ≤ 2 * k at hBud
  rw [show U.card = 7 from h7] at hBud
  have hCol (y : Fin 67) (hy : y ∈ Y) : bareContacts G S y = bareContacts G T y := by
    have hyX := (mem_sdiff.mp hy).1
    apply congrArg Finset.card
    apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter_left hXH))
    intro t ht
    obtain ⟨htS,hyt⟩ := mem_filter.mp ht
    obtain ⟨htJ,htH⟩ := mem_inter.mp htS
    have htX : t ∈ X := mem_sdiff.mpr ⟨htH,fun h => hNo y hyX t h hyt⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨htJ,htX⟩,hyt⟩
  have hLow : (∑ _y ∈ Y, (2 : ℕ)) ≤ ∑ y ∈ Y, (bareContacts G T y + d y) := by
    apply sum_le_sum
    intro y hy
    have hyU : y ∉ U := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    simp only [d,if_neg hyU,Nat.sub_zero,hCol y hy]
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hLow
  have hCut := sum_outside_contacts (H := X) (hJ.mono (coe_subset.mpr (show T ⊆ J from inter_subset_left)))
  have hYeq : X \ T = Y := by
    ext x
    simp only [T,Y,mem_inter,mem_sdiff]
    tauto
  rw [hYeq] at hCut
  have hTδ : (∑ x ∈ T, (7 - spokes G H x)) ≤ δ :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hXH) (fun _ _ _ => Nat.zero_le _)
  have hRow (x : Fin 67) (hx : x ∈ T) : bareContacts G X x ≤ 3 + (7 - spokes G H x) := by
    obtain ⟨_,hxX⟩ := mem_inter.mp hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hSp := ctx.spokesCap x hxH
    have hGrade := rank_twelve_no_p_seven_mark_grade_le_ten ctx hH hAlpha hP h7 hxH
    have hCap := card_le_card (filter_subset_filter (Bare G x) hXH)
    change bareContacts G X x ≤ bareContacts G H x at hCap
    obtain ⟨hB,hC⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hC] at hB
    omega
  have hUp := sum_le_sum hRow
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hUp
  omega

#print axioms rank_twelve_no_p_seven_cone_needs_mixed_bare_edge

open Classical in
theorem rank_twelve_no_p_seven_isolated_of_no_bare_mixed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun x => spokes G H x = 8).card = 7) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    (∀ x ∈ X, ∀ y ∈ U, ¬ Bare G x y) → ∀ u ∈ U, ∀ v ∈ H, ¬ G.Adj u v := by
  intro U X hNo u hu v hv huv
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  have hMiss (l : Fin 67) (hl : l ∈ (lows H).filter (Bare G u)) : ¬ G.Adj v l :=
    fun h => (mem_filter.mp hl).2.2 ⟨v,huv.symm,h⟩
  obtain ⟨J,hJ,hJ12,_,_,hJ7,hRet⟩ := rank_twelve_no_p_seven_cone_terminal ctx hH hAlpha hP h7 huH hu8 hv hMiss
  obtain ⟨x,hx,y,hy,hxy⟩ := rank_twelve_no_p_seven_cone_needs_mixed_bare_edge
    ctx hH hAlpha hP h7 huH hu8 hJ hJ12 hJ7 hRet
  exact hNo x hx y hy hxy

#print axioms rank_twelve_no_p_seven_isolated_of_no_bare_mixed
end Erdos151.Order67
