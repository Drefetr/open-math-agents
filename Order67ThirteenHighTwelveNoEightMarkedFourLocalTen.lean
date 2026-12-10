import Order67ThirteenHighTwelveNoEightMarkedFourExteriorGrades

/-! A retained local ten requires at least three grade-ten highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_local_ten_at_least_three_grade_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hvI : v ∉ I) (hTotal : 8 ≤ bareContacts G I v) :
    3 ≤ ((I ∩ H).filter (fun x => bareDegree G x = 10)).card := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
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
  change T.card ≤ 4 at hWidth
  change 3 ≤ P.card
  omega

open Classical in
theorem rank_twelve_no_eight_local_ten_two_non_tens_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hvI : v ∉ I) (hTotal : 8 ≤ bareContacts G I v)
    (hNon : 2 ≤ ((I ∩ H).filter (fun x => bareDegree G x ≠ 10)).card) : False := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  let N := T.filter (fun x => bareDegree G x ≠ 10)
  have hP := rank_twelve_no_eight_local_ten_at_least_three_grade_ten c hH hAlpha hSpokes
    hI hLocal hI10 hWidth hvI hTotal
  change 3 ≤ P.card at hP
  change 2 ≤ N.card at hNon
  change T.card ≤ 4 at hWidth
  have hPartition : P.card + N.card = T.card := by
    have he : N = T \ P := by ext x; simp [N, P]; tauto
    rw [he, card_sdiff_of_subset (filter_subset _ _)]
    change P.card + (T.card - P.card) = T.card
    have hs := card_le_card (filter_subset (fun x => bareDegree G x = 10) T)
    change P.card ≤ T.card at hs
    omega
  omega

#print axioms rank_twelve_no_eight_local_ten_at_least_three_grade_ten
#print axioms rank_twelve_no_eight_local_ten_two_non_tens_impossible
end Erdos151.Order67
