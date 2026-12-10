import Order67ThirteenHighTwelveElevenThreeLocalNoATenFinish

/-! Two retained (9,6) highs sharpen the eleven-set raw bound. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_two_nine_six_retaining_five_low_nine_total_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {q a b : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hqH : q ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 5 ≤ bareContacts G (I \ H) q)
    (hTotal : 9 ≤ bareContacts G I q)
    (ha : a ∈ I ∩ H) (hb : b ∈ I ∩ H) (hab : a ≠ b)
    (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hb9 : bareDegree G b = 9) (hb6 : spokes G H b = 6) : False := by
  let T := I ∩ H
  let P : Finset (Fin 67) := {a,b}
  have hPsub : P ⊆ T := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hP2 : P.card = 2 := by simp [P, hab]
  have hEach : ∀ x ∈ T, bareDegree G x + (if x ∈ P then 1 else 0) ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    by_cases hxP : x ∈ P
    · simp only [P, mem_insert, mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · simp [P, ha9, ha6]
      · simp [P, hb9, hb6]
    · have hh := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2
      simp [hxP, hh]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have he : T.filter (· ∈ P) = P := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hPsub h, h⟩⟩
  rw [he, hP2] at hHigh
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hqH hI hI11 hRet
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hLocal := retained_contacts_local_of_successor_cap hqH hI (k := 2) (by omega)
    (fun K hK hKsize hqK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hqK)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card ≤ 6 at hWidth
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  omega

#print axioms rank_twelve_eleven_two_nine_six_retaining_five_low_nine_total_impossible
end Erdos151.Order67
