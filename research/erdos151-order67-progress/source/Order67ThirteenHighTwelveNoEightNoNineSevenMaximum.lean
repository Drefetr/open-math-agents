import Order67ThirteenHighTwelveMaximumProfile

/-! Maximum twelve-sets under the grade-nine cap without the (9,7) type. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_maximum
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ t ∈ H, spokes G H t ≤ 7)
    (hB : ∀ t ∈ H, bareDegree G t ≤ 9)
    (hNoA : ∀ t ∈ H, spokes G H t = 7 → bareDegree G t ≤ 8)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    8 ≤ (I ∩ H).card ∧ 6 ≤ (H.filter (fun t => spokes G H t = 7)).card := by
  let S := I ∩ H
  let W := S.filter (fun t => spokes G H t = 7)
  have hDef : (∑ t ∈ S, (7 - spokes G H t)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hEach (t : Fin 67) (ht : t ∈ S) : bareDegree G t ≤ 8 + (7 - spokes G H t) := by
    have htH := (mem_inter.mp ht).2
    by_cases h : spokes G H t = 7
    · simpa [h] using hNoA t htH h
    · have hs := hSp t htH
      have hb := hB t htH
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hCard : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI hLocal hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ t ∈ I, bareDegree G t) = effective G I + _ at hRaw
  have hWidth : 8 ≤ S.card := by omega
  refine ⟨hWidth, ?_⟩
  have hOthers : (S \ W).card ≤ ∑ t ∈ S, (7 - spokes G H t) := by
    calc
      _ = ∑ _t ∈ S \ W, (1 : ℕ) := by simp
      _ ≤ ∑ t ∈ S \ W, (7 - spokes G H t) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨htS, htW⟩ := mem_sdiff.mp ht
        have htLe := hSp t (mem_inter.mp htS).2
        have htNe : spokes G H t ≠ 7 := fun h => htW (mem_filter.mpr ⟨htS, h⟩)
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have hWSub : W ⊆ H.filter (fun t => spokes G H t = 7) :=
    filter_subset_filter _ (show S ⊆ H from inter_subset_right)
  have hWCard := card_le_card hWSub
  have hPartition := card_sdiff_add_card_eq_card (show W ⊆ S from filter_subset _ _)
  omega

#print axioms rank_twelve_no_eight_no_nine_seven_maximum
end Erdos151.Order67
