import Order67ThirteenHighTwelveElevenThreeLocalNoALeafNineLocal

/-! Near-leaf nines of width at most two are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hRet : 6 ≤ bareContacts G (I \ H) q) : False := by
  let T := I ∩ H
  have hLocal := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_nine_local c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7 hI hI9 hWidth hRet
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x = u then 2 else 0) := by
    intro x hx
    by_cases he : x = u
    · subst x; simp [hu11]
    · have hh := rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_grade_cap c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hNoA hNoTen (mem_inter.mp hx).2 he
      simp [he, hh]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul] at hHigh
  have hUCard : (T.filter (· = u)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hRetTotal : 6 ≤ bareContacts G I q := by
    have hh := card_le_card (filter_subset_filter (Bare G q) (sdiff_subset : I \ H ⊆ I))
    change bareContacts G (I \ H) q ≤ bareContacts G I q at hh
    omega
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  change T.card ≤ 2 at hWidth
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_nine_impossible
end Erdos151.Order67
