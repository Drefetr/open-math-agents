import Order67PEmptyFourWidthSixGrades

/-! A width-six twelve-terminal gives an odd cut with even column sums. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_four_width_six_impossible
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (huJ : u ∉ J) (hJ12 : J.card = 12)
    (hLocal : OrdinaryLocal G J) (hS6 : (J ∩ H).card = 6)
    (hr : 5 ≤ bareContacts G (J \ H) u)
    (hd : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0)
    (hk : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 3)
    (hShort : (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
      (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) = 0) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let T := J ∩ U
  let X := H \ U
  let Z := J ∩ X
  let S := J ∩ H
  let A := X.filter (fun y => 0 < bareContacts G U y)
  obtain ⟨hTG,hZG,hRoot,hOff⟩ :=
    noP_four_width_six_grade_profile hG hNo14 hH hLow hSpokes hAlpha hP hJ huJ hJ12 hLocal hS6 hr hd hk
  have ht : T.card = 3 := hk
  have hZ3 : Z.card = 3 := by
    have hPart := card_sdiff_add_card_inter S U
    have hEq : S ∩ U = T := by ext x; simp only [S,T,U,mem_inter,mem_filter]; tauto
    have hDiff : S \ U = Z := by ext x; simp [S,Z,X,and_assoc]
    change S.card = 6 at hS6
    rw [hEq,hDiff,hS6,ht] at hPart
    omega
  have hAvoid (x : Fin 67) (hx : x ∈ Z) :=
    noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp (mem_inter.mp hx).2).1 (hZG x hx).2 (hZG x hx).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
  have hUInd : G.IsIndepSet U := (hAvoid x hx).1
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hUS : U = insert u T := by
    symm
    apply eq_of_subset_of_card_le (insert_subset huU inter_subset_right)
    rw [card_insert_of_notMem (fun h => huJ (mem_inter.mp h).1),ht]
    exact hCount.le
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hNoU (y : Fin 67) (hyJ : y ∈ J) (hyH : y ∈ H) : ¬ Bare G u y := by
    intro h
    have hs : insert y ((J \ H).filter (Bare G u)) ⊆ J.filter (Bare G u) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨hyJ,h⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    have hh := card_le_card hs
    rw [card_insert_of_notMem (fun he => (mem_sdiff.mp (mem_filter.mp he).1).2 hyH)] at hh
    change bareContacts G (J \ H) u + 1 ≤ bareContacts G J u at hh
    omega
  have hRows (z : Fin 67) (hz : z ∈ T) : bareContacts G A z = 1 := by
    obtain ⟨hzJ,hzU⟩ := mem_inter.mp hz
    obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
    have h9 := hTG z hz
    obtain ⟨_,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) z
    have hf : H.filter (Bare G z) = A.filter (Bare G z) := by
      apply Subset.antisymm _ (filter_subset_filter _ ((filter_subset _ _).trans sdiff_subset))
      intro y hy
      obtain ⟨hyH,hzy⟩ := mem_filter.mp hy
      have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,fun hh => hUInd hzU hh hzy.1.ne hzy.1⟩
      have hActive : 0 < bareContacts G U y := card_pos.mpr ⟨z,mem_filter.mpr ⟨hzU,hSymm hzy⟩⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hyX,hActive⟩,hzy⟩
    have hEq : bareContacts G H z = bareContacts G A z := congrArg card hf
    omega
  have hColumns (y : Fin 67) (hy : y ∈ A) : bareContacts G T y = 2 := by
    obtain ⟨hyX,hyA⟩ := mem_filter.mp hy
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    obtain ⟨z,hz⟩ := card_pos.mp hyA
    obtain ⟨hzU,hyz⟩ := mem_filter.mp hz
    have hyJ : y ∉ J := by
      intro hyJ
      rw [hUS] at hzU
      rcases mem_insert.mp hzU with rfl | hzT
      · exact hNoU y hyJ hyH (hSymm hyz)
      · exact hJ hyJ (mem_inter.mp hzT).1 hyz.1.ne hyz.1
    have hyu : y ≠ u := fun he => hyU (he ▸ huU)
    have hyW : y ∈ (H \ J).erase u := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
    have hh := single_le_sum (s := (H \ J).erase u)
      (f := fun v => 2 - bareContacts G S v - (if v ∈ U then 1 else 0))
      (fun _ _ => Nat.zero_le _) hyW
    change (∑ v ∈ (H \ J).erase u, (2 - bareContacts G S v - (if v ∈ U then 1 else 0))) = 0 at hShort
    rw [if_neg hyU,tsub_zero,hShort] at hh
    have hf : S.filter (Bare G y) = T.filter (Bare G y) := by
      apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter Subset.rfl (filter_subset _ _)))
      intro a ha
      obtain ⟨haS,hya⟩ := mem_filter.mp ha
      obtain ⟨haJ,haH⟩ := mem_inter.mp haS
      by_cases haU : a ∈ U
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨haJ,haU⟩,hya⟩
      · have haZ : a ∈ Z := mem_inter.mpr ⟨haJ,mem_sdiff.mpr ⟨haH,haU⟩⟩
        exact ((hAvoid a haZ).2 y hyH (hSymm hya) z hzU hyz.1).elim
    have he : bareContacts G S y = bareContacts G T y := congrArg card hf
    have hLe : bareContacts G S y ≤ bareContacts G J y :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    have hCap := hOff y hyu
    omega
  have hRow := sum_congr (s₁ := T) rfl hRows
  have hCol := sum_congr (s₁ := A) rfl hColumns
  rw [sum_bareContacts_comm T A,sum_const,smul_eq_mul,mul_one,ht] at hRow
  rw [sum_const,smul_eq_mul] at hCol
  change (∑ y ∈ A, bareContacts G T y) = 3 at hRow
  change (∑ y ∈ A, bareContacts G T y) = A.card * 2 at hCol
  rw [hRow] at hCol
  omega

#print axioms noP_four_width_six_impossible
end Erdos151.Order67.ThirteenHighThirteen