import Order67PEmptyFourFiveInactiveNoA


/-! A saturated one-leaf grade-eleven row contradicts the maximum thirteen-set. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_six_inactive_saturated_parent_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p b u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let K := X.filter fun x => ∀ y ∈ U, ¬ G.Adj x y
    K.card = 6 → b ∈ K → bareDegree G b = 10 → spokes G H b = 7 →
    u ∈ U → Bare G p u → p ∈ H →
    (∀ x ∈ K, x ≠ b → Bare G p x) →
    (∀ x ∈ K, x ≠ b → bareDegree G x = 10 → spokes G H x = 7 → Bare G b x) → False := by
  intro U X K hK6 hbK hb10 hb7 hu hpu hp hSpokesP hAatB
  obtain ⟨I,hI'⟩ := G.exists_isNIndepSet_indepNum
  have hI13 : I.card = 13 := hI'.card_eq.trans hAlpha
  have hI := hI'.isIndepSet
  let S := I ∩ H
  let T := I ∩ X
  let A := T.filter fun x => bareDegree G x = 10
  let B := ∑ x ∈ I, bareDegree G x
  obtain ⟨hUI,hd,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  change U ⊆ I at hUI
  change (∑ x ∈ S, (7 - spokes G H x)) = 0 at hd
  have hpI : p ∉ I := fun h => hI h (hUI hu) hpu.1.ne hpu.1
  have hf : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  obtain ⟨hT3,hCross⟩ :=
    noP_four_maximum_type_a_crossing_bound hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  obtain ⟨hTK,hNeed⟩ :=
    noP_four_maximum_selected_a_needs_three_omitted_inactive hG hNo14 hH hLow hSpokes hAlpha hP hCount hI hI13
  change T ⊆ K at hTK
  change 3 ≤ T.card at hT3
  change 2 * (9 - T.card) ≤ 4 + 2 * T.card + A.card at hCross
  have h7 (x : Fin 67) (hx : x ∈ T) : spokes G H x = 7 := by
    obtain ⟨hxI,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hDef := single_le_sum (s := S) (f := fun y => 7 - spokes G H y) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hxI,hxH⟩)
    have hSp := hSpokes x hxH
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + if x ∈ A then 1 else 0 := by
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH (mem_filter.mp hxU).2
      omega
    · have hxT : x ∈ T := mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hxH
      have hx7 := h7 x hxT
      by_cases hxA : x ∈ A
      · simp [hxA,(mem_filter.mp hxA).2]
      · have hx10 : bareDegree G x ≠ 10 := fun h => hxA (mem_filter.mpr ⟨hxT,h⟩)
        rw [if_neg hxA]
        omega
  have hAinS : A ⊆ S := (filter_subset _ _).trans (inter_subset_inter Subset.rfl sdiff_subset)
  have hSel : S.filter (fun x => x ∈ A) = A := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hAinS h,h⟩⟩
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,hSel,sum_const,smul_eq_mul,mul_one] at hSum
  have hL := sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hUS : U ⊆ S := fun x hx => mem_inter.mpr ⟨hUI hx,(mem_filter.mp hx).1⟩
  have hST : S \ U = T := by ext x; simp [S,T,X,and_assoc]
  have hN := card_sdiff_add_card_eq_card hUS
  rw [hST,show U.card = 4 from hCount] at hN
  have hRaw : B ≤ 81 + 4 * T.card + A.card := by omega
  have hEx (hbI : b ∉ I) : 95 + (T.card + 1 - 2) ≤ B := by
    have hSub : insert u T ⊆ I.filter (Bare G p) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxT
      · exact mem_filter.mpr ⟨hUI hu,hpu⟩
      · have hxI := (mem_inter.mp hxT).1
        exact mem_filter.mpr ⟨hxI,hSpokesP x (hTK hxT) (fun he => hbI (he ▸ hxI))⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 hu)] at hh
    change T.card + 1 ≤ bareContacts G I p at hh
    have hc := TwelveHighUpper.effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hI hpI
    simp only [sdiff_empty] at hc
    change effective G I + (bareContacts G I p - 2) ≤ B at hc
    omega
  have hKPart := card_sdiff_add_card_inter K I
  have hkEq : K ∩ I = T := by
    rw [inter_comm K I]
    apply Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _))
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,hTK hx⟩
  rw [hkEq,hK6] at hKPart
  have hbX := (mem_filter.mp hbK).1
  have hbH := (mem_sdiff.mp hbX).1
  by_cases hT4 : 4 ≤ T.card
  · have hNotI (x : Fin 67) (hx : x ∈ K) (hb : bareDegree G x = 10) : x ∉ I := by
      intro hxI
      have hh := hNeed x (mem_inter.mpr ⟨hxI,(mem_filter.mp hx).1⟩) hb
      change 3 ≤ (K \ I).card at hh
      omega
    have hA0 : A.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxT,hx10⟩ := mem_filter.mp hx
      exact hNotI x (hTK hxT) hx10 (mem_inter.mp hxT).1
    obtain ⟨R,hRX,hRType,hRpos,_,_⟩ :=
      noP_four_ten_seven_has_inactive_companions hG hNo14 hH hLow hSpokes hAlpha hP hCount hbH hb7 hb10
    obtain ⟨c,hc⟩ := card_pos.mp hRpos
    obtain ⟨hcb,hc10,_,hcInact⟩ := hRType c hc
    have hcK : c ∈ K := mem_filter.mpr ⟨hRX hc,hcInact⟩
    have hSub : ({b,c} : Finset (Fin 67)) ⊆ K \ I :=
      insert_subset (mem_sdiff.mpr ⟨hbK,hNotI b hbK hb10⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hcK,hNotI c hcK hc10⟩))
    have hh := card_le_card hSub
    rw [card_pair hcb.symm] at hh
    have he := hEx (hNotI b hbK hb10)
    omega
  · have hTA : A.card ≤ T.card := card_le_card (filter_subset _ _)
    change A.card ≤ T.card at hTA
    have hbI : b ∈ I := by
      by_contra h
      have he := hEx h
      omega
    have hbA : b ∈ A := mem_filter.mpr ⟨mem_inter.mpr ⟨hbI,hbX⟩,hb10⟩
    have hcPos : 0 < (A.erase b).card := by rw [card_erase_of_mem hbA]; omega
    obtain ⟨c,hc⟩ := card_pos.mp hcPos
    obtain ⟨hcb,hcT,hc10⟩ := (mem_erase.mp hc).imp_right mem_filter.mp
    exact hI hbI (mem_inter.mp hcT).1 hcb.symm (hAatB c (hTK hcT) hcb hc10 (h7 c hcT)).1

#print axioms noP_four_six_inactive_saturated_parent_impossible
end Erdos151.Order67.ThirteenHighThirteen
