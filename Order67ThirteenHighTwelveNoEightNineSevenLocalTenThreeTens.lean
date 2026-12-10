import Order67ThirteenHighTwelveNoEightNineSevenSuccessorDichotomy

/-! The remaining local ten has three degree-ten and one degree-nine highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_three_tens
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) :
    ((I ∩ H).filter (fun x => bareDegree G x = 10)).card = 3 ∧
    (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤ 7 ∧
    (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10),
      bareDegree G x = 9 ∧ 6 ≤ spokes G H x) := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  let Z := T \ P
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hvH, hvI ⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + T.card at hBudget
  have hDef : spokeDeficit G H I = T.card + ∑ x ∈ T, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ T, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ T, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI10, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ T, (7 - spokes G H x)) ≤ 7 := by omega
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x ∈ P then 1 else 0) := by
    intro x hx
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_inter.mp hx).2
    by_cases he : bareDegree G x = 10
    · have hp : x ∈ P := mem_filter.mpr ⟨ hx, he ⟩
      simp [hp, he]
    · by_cases hp : x ∈ P <;> simp [hp] <;> omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hInd : (∑ x ∈ T, if x ∈ P then 1 else 0) = P.card := by
    have he : T.filter (fun x => x ∈ P) = P := by ext x; simp [P, and_assoc]
    rw [← sum_filter, he]
    simp
  rw [hInd] at hHigh
  change T.card = 4 at hWidth
  have hP3 : 3 ≤ P.card := by omega
  have hEachP : ∀ x ∈ P, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    have hs := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes (mem_inter.mp hxT).2 hx10
    omega
  have hSumP := sum_le_sum hEachP
  rw [sum_const, smul_eq_mul] at hSumP
  have hDom := sum_le_sum_of_subset_of_nonneg (s := P) (t := T)
    (f := fun x => 7 - spokes G H x) (filter_subset _ _) (by intros; omega)
  have hPexact : P.card = 3 := by omega
  have hZ1 : Z.card = 1 := by
    change (T \ P).card = 1
    rw [card_sdiff_of_subset (filter_subset _ _), hPexact, hWidth]
  have hGradeSplit := sum_sdiff (f := fun x => bareDegree G x) (show P ⊆ T from filter_subset _ _)
  change (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ P, bareDegree G x) = _ at hGradeSplit
  have hPgrade : (∑ x ∈ P, bareDegree G x) = 30 := by
    calc
      _ = ∑ _x ∈ P, (10 : Nat) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
      _ = 30 := by simp [hPexact]
  have hZgrade : ∀ x ∈ Z, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxP := (mem_sdiff.mp hx).2
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_inter.mp hxT).2
    have hn : bareDegree G x ≠ 10 := fun he => hxP (mem_filter.mpr ⟨ hxT, he ⟩)
    omega
  have hZsum := sum_le_sum hZgrade
  rw [sum_const, smul_eq_mul, hZ1] at hZsum
  have hZeq : (∑ x ∈ Z, bareDegree G x) = ∑ _x ∈ Z, (9 : Nat) := by
    simp only [sum_const, smul_eq_mul, hZ1]
    omega
  have hZpoint := (sum_eq_sum_iff_of_le hZgrade).mp hZeq
  have hZdef : (∑ x ∈ Z, (7 - spokes G H x)) ≤ 1 := by
    have hs := sum_sdiff (f := fun x => 7 - spokes G H x) (show P ⊆ T from filter_subset _ _)
    change (∑ x ∈ Z, (7 - spokes G H x)) + (∑ x ∈ P, (7 - spokes G H x)) = _ at hs
    omega
  refine ⟨ hPexact, hDelta, ?_ ⟩
  intro x hx
  have hxT := (mem_filter.mp hx).1
  have hxNot := (mem_filter.mp hx).2
  have hxZ : x ∈ Z := mem_sdiff.mpr ⟨ hxT, fun hp => hxNot (mem_filter.mp hp).2 ⟩
  have hTerm := single_le_sum (s := Z) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hxZ
  exact ⟨ hZpoint x hxZ, by omega ⟩

#print axioms rank_twelve_no_eight_nine_seven_local_ten_three_tens
end Erdos151.Order67
