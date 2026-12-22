import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTenNoHub

/-! Equality in a hub-omitting near-leaf ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_tight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q) :
    (I ∩ H).card = 4 ∧ (∀ x ∈ I ∩ H, bareDegree G x = 9) ∧
      ∀ y ∉ I, y ≠ q → bareContacts G I y ≤ 2 := by
  let T := I ∩ H
  have huI := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_omits_hub c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI10 hWidth hRet
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxH (fun he => huI (he ▸ hxI))
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hLocal := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_local c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hI hI10 hWidth hRet
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRetTotal : 5 ≤ bareContacts G I q := by
    have hh := card_le_card (filter_subset_filter (Bare G q) (sdiff_subset : I \ H ⊆ I))
    change bareContacts G (I \ H) q ≤ bareContacts G I q at hh
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  have hT4 : T.card = 4 := by omega
  have hEqSum : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, 9 := by
    simp only [sum_const, smul_eq_mul, hT4]
    omega
  have hAll9 := (sum_eq_sum_iff_of_le hEach).mp hEqSum
  refine ⟨hT4, hAll9, ?_⟩
  intro y hyI hyq
  have hSub : ({q,y} : Finset (Fin 67)) ⊆ univ \ I := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, hqI⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hyI⟩
  have hh := sum_le_sum_of_subset_of_nonneg (s := ({q,y} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2) hSub (fun _ _ _ => Nat.zero_le _)
  simp [hyq.symm] at hh
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_tight
end Erdos151.Order67
