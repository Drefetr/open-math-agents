import Order67ThirteenHighElevenZeroSixSpokeNearFiveTen

/-! A two-dominating five-high support cannot coexist with a saturated maximum eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem independent_high_supports_shortage_excess_bound
    {G : SimpleGraph (Fin 67)} {H I U : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hU : G.IsIndepSet U) (hUH : U ⊆ H) :
    2 * (I ∩ H).card ≤ 2 * U.card + (∑ x ∈ univ \ I, (bareContacts G I x - 2)) +
      ∑ x ∈ H \ U, (2 - bareContacts G U x) := by
  let S := I ∩ H
  let E := ∑ x ∈ univ \ I, (bareContacts G I x - 2)
  have hLower := sum_le_sum (s := S \ U) (f := fun _ => 2)
    (g := fun x => bareContacts G U x + (2 - bareContacts G U x)) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hLower
  have hSD : S \ U ⊆ H \ U := sdiff_subset_sdiff_left U inter_subset_right
  have hShort := sum_le_sum_of_subset_of_nonneg hSD (f := fun x => 2 - bareContacts G U x)
    (fun _ _ _ => Nat.zero_le _)
  have hZero {A B : Finset (Fin 67)} (hA : G.IsIndepSet A) (hB : B ⊆ A)
      {x : Fin 67} (hx : x ∈ A) : bareContacts G B x = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro y hy hxy
    exact hA hx (hB hy) hxy.1.ne hxy.1
  have hS := sum_sdiff (f := bareContacts G U) (inter_subset_left : S ∩ U ⊆ S)
  rw [sdiff_inter_self_left,sum_eq_zero (fun x hx => hZero hU (Subset.rfl) (mem_inter.mp hx).2),add_zero] at hS
  have hV := sum_sdiff (f := bareContacts G S) (inter_subset_right : S ∩ U ⊆ U)
  have he : U \ (S ∩ U) = U \ S := by ext x; simp
  have hSI : S ⊆ I := inter_subset_left
  rw [he,sum_eq_zero (fun x hx => hZero hI hSI (hSI (mem_inter.mp hx).1)),add_zero] at hV
  have hSwap := sum_bareContacts_comm (G := G) S U
  have hSub : U \ S ⊆ univ \ I := by
    intro x hx
    obtain ⟨hxU,hxS⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hxI => hxS (mem_inter.mpr ⟨hxI,hUH hxU⟩)⟩
  have hUpper := sum_le_sum (s := U \ S) (f := bareContacts G S)
    (g := fun x => 2 + (bareContacts G I x - 2)) (fun x _ => by
      have hh : bareContacts G S x ≤ bareContacts G I x :=
        card_le_card (filter_subset_filter _ hSI)
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hUpper
  have hE := sum_le_sum_of_subset_of_nonneg hSub (f := fun x => bareContacts G I x - 2)
    (fun _ _ _ => Nat.zero_le _)
  change _ ≤ E at hE
  have hPart := card_sdiff_add_card_inter S U
  have hPartU := card_sdiff_add_card_inter U S
  rw [inter_comm U S] at hPartU
  change 2 * S.card ≤ 2 * U.card + E + ∑ x ∈ H \ U, (2 - bareContacts G U x)
  omega

open Classical in
theorem rank_eleven_six_spoke_no_nine_six_near_five_ten_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 5)
    (hLow : 5 ≤ bareContacts G (J \ H) v) (hRet : 7 ≤ bareContacts G J v) : False := by
  obtain ⟨hU5,_,_,hTwo⟩ := rank_eleven_six_spoke_no_nine_six_near_five_ten_profile
    c hH hAlpha hSp hGrade hNo hvH hJ hJ10 hWidth hLow hRet
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hI11 := hI.2.trans hAlpha
  let S := I ∩ H
  let Y := S.filter (fun x => bareDegree G x = 9)
  let U := J ∩ H
  let E := ∑ x ∈ univ \ I, (bareContacts G I x - 2)
  have hU : G.IsIndepSet U := hJ.mono (coe_subset.mpr inter_subset_left)
  have hDom : ∀ x ∈ H \ U, 2 ≤ bareContacts G U x := by
    intro x hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    have hxJ : x ∉ J := fun h => hxU (mem_inter.mpr ⟨h,hxH⟩)
    exact (hTwo x (mem_sdiff.mpr ⟨hxH,hxJ⟩)).ge
  have hE := independent_high_supports_shortage_excess_bound hI.1 hU inter_subset_right
  have hShort : (∑ x ∈ H \ U, (2 - bareContacts G U x)) = 0 :=
    sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (hDom x hx))
  rw [hShort,add_zero] at hE
  change 2 * S.card ≤ 2 * U.card + E at hE
  change U.card = 5 at hU5
  have hRaw := bareDegree_sum_eq_effective_add_excess hI.1
  change (∑ x ∈ I, bareDegree G x) = effective G I + E at hRaw
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI.1
    (ordinary_local_of_maximum_independent hI.1 (hI11.trans hAlpha.symm)) hI11
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hb := c.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hb
  have hHi (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (if x ∈ Y then 1 else 0) := by
    have hg := hGrade x (mem_inter.mp hx).2
    by_cases h9 : bareDegree G x = 9
    · simp [Y,hx,h9]
    simp [Y,h9]
    omega
  have hHiSum := sum_le_sum hHi
  have he : S.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHiSum
  have hProfile := (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI.1 hI11).2
  rcases hProfile with ⟨h6,hY1,_⟩ | ⟨h7,hY0,_⟩
  · change S.card = 6 at h6
    change Y.card = 1 at hY1
    omega
  · change S.card = 7 at h7
    change Y.card = 0 at hY0
    omega

#print axioms rank_eleven_six_spoke_no_nine_six_near_five_ten_impossible
end Erdos151.Order67
