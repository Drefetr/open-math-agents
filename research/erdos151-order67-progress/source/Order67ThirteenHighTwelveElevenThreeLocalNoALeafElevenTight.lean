import Order67ThirteenHighTwelveElevenThreeLocalNoAStrongEnvelope

/-! Equality in a near-leaf eleven-set under the strong grade envelope. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_tight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ ManyHigh.bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ ManyHigh.bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqH : q ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 4 ≤ bareContacts G (I \ H) q) :
    (I ∩ H).card = 6 ∧ (∑ x ∈ I, bareDegree G x) = 76 ∧ u ∉ I ∧
      ∀ y ∉ I, y ≠ q → bareContacts G I y ≤ 2 := by
  let T := I ∩ H
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hqH hI hI11 hRet
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 at hDelta
  have huI : u ∉ I := by
    intro huI
    have hh := single_le_sum (s := T) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    exact rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_deficit_bound c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hxH (fun he => huI (he ▸ hxI))
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hLocal := retained_contacts_local_of_successor_cap hqH hI (k := 2) (by omega)
    (fun K hK hKsize hqK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hqK)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRetTotal : 4 ≤ bareContacts G I q := by
    have hh := card_le_card (filter_subset_filter (Bare G q) (sdiff_subset : I \ H ⊆ I))
    change bareContacts G (I \ H) q ≤ bareContacts G I q at hh
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card ≤ 6 at hWidth
  have hT6 : T.card = 6 := by omega
  have hRaw76 : (∑ x ∈ I, bareDegree G x) = 76 := by omega
  refine ⟨hT6, hRaw76, huI, ?_⟩
  intro y hyI hyq
  have hPair : ({q,y} : Finset (Fin 67)) ⊆ univ \ I := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, hqI⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hyI⟩
  have hh := sum_le_sum_of_subset_of_nonneg (s := ({q,y} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2) hPair (fun _ _ _ => Nat.zero_le _)
  simp [hyq.symm] at hh
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_eleven_tight
end Erdos151.Order67
