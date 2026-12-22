import Order67ThirteenHighTenLowDegreeFinal

/-! Locality and exact private-fibre capacities for narrow eights under the grade-seven cap. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts fiber fiber_contact fiber_private fiber_card_le_two
  sum_fiber_sizes oneContact step_high_bound)
open ElevenHighThirteen (effective)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}

private theorem grade_seven_bare_sum_bound (ctx : ManyHigh.Context G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7) (I : Finset (Fin 67)) :
    (∑ y ∈ I, bareDegree G y) ≤ 5 * I.card + 2 * (I ∩ H).card := by
  have hCap := ctx.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := sum_le_sum (s := I ∩ H) (g := fun _ => 7) (fun y hy => hGrade y (mem_inter.mp hy).2)
  rw [sum_const,smul_eq_mul] at hHigh
  omega

theorem nine_width_le_three_impossible_of_grade_seven (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7)
    (hJ : G.IsIndepSet J) (hNine : J.card = 9) (hWidth : (J ∩ H).card ≤ 3) : False := by
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hf := (local_nine_or_ten_floors ctx hJ hLoc).1 hNine
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ y ∈ J, bareDegree G y) = effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
    have hCap := grade_seven_bare_sum_bound ctx hGrade J
    omega
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hK10 : K.card = 10 := by rw [hStep.size,hNine]
  have hKW : (K ∩ H).card ≤ 5 := (step_high_bound (H := H) hStep).trans (by omega)
  have hLoc := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hf := (local_nine_or_ten_floors ctx hK hLoc).2 hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ y ∈ K, bareDegree G y) = effective G K + ∑ y ∈ univ \ K, (bareContacts G K y - 2) at hRaw
  have hCap := grade_seven_bare_sum_bound ctx hGrade K
  omega

theorem eight_width_le_one_local_of_grade_seven (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7)
    (hJ : G.IsIndepSet J) (hEight : J.card = 8) (hWidth : (J ∩ H).card ≤ 1) : OrdinaryLocal G J := by
  by_contra hN
  obtain ⟨I,hI,hStep⟩ := exists_ordinary_enlargement_step hJ hN
  have hI9 : I.card = 9 := by rw [hStep.size,hEight]
  have hIW : (I ∩ H).card ≤ 3 := (step_high_bound (H := H) hStep).trans (by omega)
  exact nine_width_le_three_impossible_of_grade_seven ctx hAlpha hGrade hI hI9 hIW

#print axioms nine_width_le_three_impossible_of_grade_seven
#print axioms eight_width_le_one_local_of_grade_seven

private theorem degree_bound_of_context (ctx : ManyHigh.Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using ctx.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree v)

theorem narrow_eight_no_five_retained_of_grade_seven (ctx : ManyHigh.Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7)
    (hJ : G.IsIndepSet J) (hEight : J.card = 8) (hWidth : (J ∩ H).card ≤ 1)
    {x : Fin 67} (hxJ : x ∉ J) (hRetained : 5 ≤ bareContacts G J x) : False := by
  have hLoc := eight_width_le_one_local_of_grade_seven ctx hAlpha hGrade hJ hEight hWidth
  have hBudget := ordinary_local_degree_sum ctx.fourFree hJ hLoc
  have hUpper := sum_le_sum (s := J) (g := fun _ => 13) (fun y _ => degree_bound_of_context ctx y)
  rw [sum_const,smul_eq_mul,hEight] at hUpper
  have hBareOrd : bareContacts G J x ≤ ordinaryContacts G J x :=
    card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hEx := single_le_sum (s := univ \ J) (f := fun y => ordinaryContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxJ⟩)
  change ordinaryContacts G J x - 2 ≤ ordinaryExcess G J at hEx
  omega

#print axioms narrow_eight_no_five_retained_of_grade_seven

theorem local_eight_four_contact_private_pairs (ctx : ManyHigh.Context G H)
    (hJ : G.IsIndepSet J) (hEight : J.card = 8) (hLoc : OrdinaryLocal G J)
    {x : Fin 67} (hxJ : x ∉ J) (hRetained : 4 ≤ bareContacts G J x) :
    (∀ y ∉ J, y ≠ x → ordinaryContacts G J y ≤ 2) ∧
      ∀ a ∈ J, ∃ y z, y ≠ z ∧ G.Adj y z ∧ OrdinaryPrivateAt G J a y ∧ OrdinaryPrivateAt G J a z := by
  let O := univ \ J
  let F := fiber G J O
  have hxO : x ∈ O := mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
  have hBudget := ordinary_local_degree_sum ctx.fourFree hJ hLoc
  have hUpper := sum_le_sum (s := J) (g := fun _ => 13) (fun y _ => degree_bound_of_context ctx y)
  rw [sum_const,smul_eq_mul,hEight] at hUpper
  have hBareOrd : bareContacts G J x ≤ ordinaryContacts G J x :=
    card_le_card (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)
  have hEx := sum_erase_add O (fun y => ordinaryContacts G J y - 2) hxO
  change (∑ y ∈ O.erase x, (ordinaryContacts G J y - 2)) + (ordinaryContacts G J x - 2) =
    ordinaryExcess G J at hEx
  have hEx0 : (∑ y ∈ O.erase x, (ordinaryContacts G J y - 2)) = 0 := by omega
  have hO2 : ordinaryExcess G J = 2 := by omega
  have hDegree : (∑ y ∈ J, G.degree y) = 104 := by omega
  have hLedger := ordinary_private_card_add_degree_sum hJ hLoc.1
  change (∑ y ∈ J, G.degree y) + (oneContact G J O).card = 2 * (67 - J.card) + ordinaryExcess G J at hLedger
  have hFS := sum_fiber_sizes G J O
  change (∑ a ∈ J, (F a).card) = (oneContact G J O).card at hFS
  have hF (a : Fin 67) (ha : a ∈ J) : G.IsClique (F a : Set (Fin 67)) := by
    intro y hy z hz hne
    exact hLoc.2 a ha y z (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2)
      (fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2) hne
  refine ⟨?_,?_⟩
  · intro y hyJ hyX
    have hyO : y ∈ O.erase x := mem_erase.mpr ⟨hyX,mem_sdiff.mpr ⟨mem_univ _,hyJ⟩⟩
    have hyEx := single_le_sum (s := O.erase x) (f := fun z => ordinaryContacts G J z - 2)
      (fun _ _ => Nat.zero_le _) hyO
    omega
  · intro a ha
    have hRest := sum_le_sum (s := J.erase a) (g := fun _ => 2) (fun y hy =>
      fiber_card_le_two ctx.fourFree (hF y (mem_erase.mp hy).2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha,hEight] at hRest
    change (∑ y ∈ J.erase a, (F y).card) ≤ 14 at hRest
    have hCut := sum_erase_add J (fun y => (F y).card) ha
    have haUpper : (F a).card ≤ 2 := fiber_card_le_two ctx.fourFree (hF a ha)
    have hTwo : (F a).card = 2 := by omega
    obtain ⟨y,z,hne,he⟩ := card_eq_two.mp hTwo
    have hy : y ∈ F a := by rw [he]; simp
    have hz : z ∈ F a := by rw [he]; simp
    exact ⟨y,z,hne,hF a ha hy hz hne,
      fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2,
      fiber_private hz (mem_sdiff.mp (mem_filter.mp hz).1).2⟩

#print axioms local_eight_four_contact_private_pairs
end Erdos151.Order67.RankTenJoint
