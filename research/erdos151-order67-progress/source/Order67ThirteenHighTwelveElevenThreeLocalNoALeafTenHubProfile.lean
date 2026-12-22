import Order67ThirteenHighTwelveElevenThreeLocalNoALeafTenLocal

/-! A near-leaf local ten containing the hub selects three external highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_hub_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q)
    (huI : u ∈ I) :
    let V := (I ∩ H).erase u
    V.card = 3 ∧ V ⊆ (H \ bareRow G u).erase u ∧ 6 ≤ bareContacts G I q := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let T := I ∩ H
  let V := T.erase u
  have huT : u ∈ T := mem_inter.mpr ⟨huI, huH⟩
  have hqH := (mem_inter.mp hqS).2
  have huq := (mem_filter.mp (mem_inter.mp hqS).1).2
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨a, hqa, hua⟩ => huq.2 ⟨a, hua, hqa⟩⟩
  have hHighOne : 1 ≤ bareContacts G (I ∩ H) q := by
    apply Nat.succ_le_of_lt
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huT, hqu⟩⟩
  have hPartQ := bareContacts_partition (I := I) (H := H) (G := G) q
  have hTotal : 6 ≤ bareContacts G I q := by omega
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hLocal := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_local c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hI hI10 hWidth hRet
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
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  have hT4 : T.card = 4 := by omega
  have hV3 : V.card = 3 := by change (T.erase u).card = 3; rw [card_erase_of_mem huT, hT4]
  have hSub : V ⊆ W := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxT := mem_of_mem_erase hx
    have hxI := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxB : x ∉ B := by
      intro hxB
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  exact ⟨hV3, hSub, hTotal⟩

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_hub_profile
end Erdos151.Order67
