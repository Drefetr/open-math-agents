import Order67PEmptyFourTenSevenOffRoot

/-! A type-A terminal selects inactive type-A companions. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_ten_seven_has_inactive_companions
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {a : Fin 67} (ha : a ∈ H) (ha7 : spokes G H a = 7) (ha10 : bareDegree G a = 10) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ T : Finset (Fin 67), T ⊆ X ∧
      (∀ x ∈ T, x ≠ a ∧ bareDegree G x = 10 ∧ spokes G H x = 7 ∧ ∀ u ∈ U, ¬ G.Adj x u) ∧
      1 ≤ T.card ∧ ((∃ u ∈ U, bareDegree G u = 8) → 2 ≤ T.card) ∧
      ((∀ u ∈ U, ¬ Bare G a u) → ∀ x ∈ T, Bare G a x) := by
  intro U X
  obtain ⟨J,hJ,hn,ht,hUJ,hKeep,hd,hB,_⟩ :=
    noP_four_ten_seven_offroot hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  let S := J ∩ H
  let A := J ∩ X
  let T := A.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 7)
  let E := U.filter (fun x => bareDegree G x = 8)
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hU4 : U.card = 4 := hCount
  have hSU : U ⊆ S := fun x hx => mem_inter.mpr ⟨hUJ hx,(mem_filter.mp hx).1⟩
  have hA : S \ U = A := by ext x; simp [S,A,X,and_assoc]
  have hA3 : A.card = 3 := by
    have hh := card_sdiff_add_card_eq_card hSU
    rw [hA,hU4,show S.card = 7 from ht] at hh
    omega
  change d ≤ 1 at hd
  have hPoint (x : Fin 67) (hx : x ∈ A) :
      bareDegree G x ≤ 9 + (7 - spokes G H x) + if x ∈ T then 1 else 0 := by
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
    have hDef := single_le_sum (s := S) (f := fun z => 7 - spokes G H z) (fun _ _ => Nat.zero_le _) hxS
    change 7 - spokes G H x ≤ d at hDef
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have h11 : bareDegree G x ≠ 11 := fun he =>
      noP_four_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH (by omega) he
    have h12 := noP_four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hxH
    have hTop := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hSp := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    by_cases h7 : spokes G H x = 7
    · by_cases h10 : bareDegree G x = 10
      · have hxT : x ∈ T := mem_filter.mpr ⟨hx,h10,h7⟩
        simp [hxT,h7,h10]
      · omega
    · omega
  have hDef := sum_le_sum_of_subset_of_nonneg (show A ⊆ S from inter_subset_inter Subset.rfl sdiff_subset)
    (f := fun x => 7 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
  have hAraw := sum_le_sum hPoint
  have he : A.filter (fun x => x ∈ T) = T := by ext x; simp [T,and_assoc]
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hAraw
  change (∑ x ∈ A, bareDegree G x) ≤ A.card * 9 + _ + T.card at hAraw
  have hHub (x : Fin 67) (hx : x ∈ U) :
      bareDegree G x + (if x ∈ E then 1 else 0) ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    by_cases hxE : x ∈ E
    · simp [hxE,(mem_filter.mp hxE).2]
    · simpa [hxE] using noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hURaw := sum_le_sum hHub
  have hUE : U.filter (fun x => x ∈ E) = E := by ext x; simp [E]
  rw [sum_add_distrib,←sum_filter,hUE,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hU4] at hURaw
  have hL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hL
  have hSum := sum_sdiff (f := bareDegree G) hSU
  rw [hA] at hSum
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  change S.card = 7 at ht
  change 90 ≤ B at hB
  change (∑ x ∈ A, (7 - spokes G H x)) ≤ d at hDef
  have hCountT : E.card + 1 ≤ T.card := by omega
  have hARow3 : (H.filter (Bare G a)).card = 3 := by
    change bareContacts G H a = 3
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    omega
  have haJ : a ∉ J := by
    intro haj
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (H.filter (Bare G a)).card by omega)
    obtain ⟨hxH,hax⟩ := mem_filter.mp hx
    exact hJ haj (hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hax⟩,hxH⟩)) hax.1.ne hax.1
  refine ⟨T,(filter_subset _ _).trans inter_subset_right,?_,by omega,?_,?_⟩
  · intro x hx
    obtain ⟨hxA,hx10,hx7⟩ := mem_filter.mp hx
    obtain ⟨hxJ,_⟩ := mem_inter.mp hxA
    refine ⟨fun he => haJ (he ▸ hxJ),hx10,hx7,?_⟩
    intro u hu hxu
    exact hJ hxJ (hUJ hu) hxu.ne hxu
  · rintro ⟨u,hu,hu8⟩
    have hPos : 0 < E.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,hu8⟩⟩
    omega
  · intro hi x hx
    have hRow : H.filter (Bare G a) = A := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyH,hay⟩ := mem_filter.mp hy
        have hyJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hay⟩,hyH⟩)
        exact mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyH,fun h => hi y h hay⟩⟩
      · rw [hA3,hARow3]
    exact (mem_filter.mp (hRow.symm ▸ (mem_filter.mp hx).1)).2

#print axioms noP_four_ten_seven_has_inactive_companions
end Erdos151.Order67.ThirteenHighThirteen
