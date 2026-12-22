import Order67ThirteenHighTwelveElevenThreeLocalNoATenCount

/-! A retained local ten omitting the unique hub has insufficient raw grade. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_local_no_a_ten_spoke_no_local_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u s q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ x ∈ H, x ≠ u → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (huI : u ∉ I) (hWidth : (I ∩ H).card ≤ 4)
    (hRet : 6 ≤ bareContacts G (I \ H) q) (hTotal : 8 ≤ bareContacts G I q) : False := by
  let T := I ∩ H
  let D := H.filter fun x => bareDegree G x = 10
  have hD2 : D.card ≤ 2 := rank_twelve_eleven_three_local_no_a_ten_spoke_at_most_two_tens c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hs hs10
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x ∈ D then 1 else 0) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hCap := hUnique x hxH hxu
    by_cases hxD : x ∈ D
    · simp only [hxD, ite_true]
      omega
    · have hn : bareDegree G x ≠ 10 := fun he => hxD (mem_filter.mpr ⟨hxH, he⟩)
      simp only [hxD, ite_false, add_zero]
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hDC : (T.filter (· ∈ D)).card ≤ 2 := by
    have hh := card_le_card (show T.filter (· ∈ D) ⊆ D from fun x hx => (mem_filter.mp hx).2)
    omega
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_local_no_a_ten_spoke_no_local_ten
end Erdos151.Order67
