import Order67ThirteenHighTwelveNoEightNineSixElevenProfile

/-! A local ten cannot retain six low and nine total contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_no_local_ten_four_high_six_low_nine_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) w)
    (hTotal : 9 ≤ bareContacts G I w) : False := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hwH, hwI ⟩)
  change effective G I + bareContacts G (I \ H) w + spokeDeficit G H I +
    markedShortage G H I w ≤ 5 * I.card + 2 * H.card + T.card at hBudget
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
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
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
  change T.card ≤ 4 at hWidth
  have hP4 : 4 ≤ P.card := by omega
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
  omega

#print axioms rank_twelve_no_eight_no_local_ten_four_high_six_low_nine_total
end Erdos151.Order67
