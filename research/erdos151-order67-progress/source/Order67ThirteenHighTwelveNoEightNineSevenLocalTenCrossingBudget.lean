import Order67ThirteenHighTwelveNoEightNineSevenLocalTenNoLowTen

/-! The D successor saturates the high crossing budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_crossing_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v)
    (hyH : y ∈ H) (hyI : y ∉ I) (hyv : y ≠ v) :
    1 ≤ bareContacts G (I ∩ H) y ∧ bareContacts G (I ∩ H) y ≤ 2 ∧ markedShortage G H I v ≤ 1 := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hBud := rank_twelve_no_eight_nine_seven_local_ten_three_tens c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth hRet hTotal
  have hP3 : P.card = 3 := hBud.1
  have hEachP : ∀ x ∈ P, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    have hs := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes (mem_inter.mp hxT).2 hx10
    omega
  have hSumP := sum_le_sum hEachP
  rw [sum_const, smul_eq_mul, hP3] at hSumP
  have hDom := sum_le_sum_of_subset_of_nonneg (s := P) (t := T)
    (f := fun x => 7 - spokes G H x) (filter_subset _ _) (by intros; omega)
  have hDelta : 6 ≤ ∑ x ∈ T, (7 - spokes G H x) := by omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hvH, hvI ⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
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
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + T.card at hBudget
  rw [hI10, hH, hDef] at hBudget
  have hShort : markedShortage G H I v ≤ 1 := by omega
  have hyTerm := single_le_sum (s := (H \ I).erase v)
    (f := fun x => 2 - bareContacts G T x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ hyv, mem_sdiff.mpr ⟨ hyH, hyI ⟩ ⟩)
  change 2 - bareContacts G T y ≤ markedShortage G H I v at hyTerm
  have hLower : 1 ≤ bareContacts G T y := by omega
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({v,y} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [Ne.symm hyv] at hEx
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hExOne := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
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
  have hSub := card_le_card (filter_subset_filter (Bare G y) (show T ⊆ I from inter_subset_left))
  change bareContacts G T y ≤ bareContacts G I y at hSub
  change T.card = 4 at hWidth
  change 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2 ∧ markedShortage G H I v ≤ 1
  omega

#print axioms rank_twelve_no_eight_nine_seven_local_ten_crossing_budget
end Erdos151.Order67
