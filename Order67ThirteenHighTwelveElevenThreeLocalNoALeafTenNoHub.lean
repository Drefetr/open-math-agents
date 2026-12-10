import Order67ThirteenHighTwelveElevenThreeLocalNoALeafHubCrossExcess

/-! A near-leaf local ten cannot contain the hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_omits_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 5 ≤ bareContacts G (I \ H) q) : u ∉ I := by
  intro huI
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let V := T.erase u
  let D := S.filter (fun x => spokes G H x = 6)
  have hProfile := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_hub_profile c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hI hI10 hWidth hRet huI
  change V.card = 3 ∧ V ⊆ W ∧ 6 ≤ bareContacts G I q at hProfile
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hD4 : D.card = 4 := hTypes.2.1
  have huV : u ∉ V := by simp [V]
  have hVI : V ⊆ I := fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).1
  have hBare : ∀ x ∈ D, Bare G u x := fun x hx => (mem_filter.mp (mem_inter.mp (mem_filter.mp hx).1).1).2
  have hCross : ∀ x ∈ V, bareContacts G D x = 2 := by
    intro x hx
    exact rank_twelve_eleven_three_no_a_no_ten_external_two_contacts_to_nine_six c hH hAlpha hSpokes
      huH hu11 hu3 hNoA hNoTen (hProfile.2.1 hx)
  have hDEx := rank_twelve_four_old_three_selected_crossings_force_two_excess hD4 hProfile.1 huI huV hVI hBare hCross
  have hqD : q ∉ D := by
    intro hqD
    have hh := (mem_filter.mp hqD).2
    omega
  have hqI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) q)
  have hDOut : D ⊆ univ \ I := by
    intro x hx
    have hux := hBare x hx
    have hxI : x ∉ I := fun hxI => hI huI hxI hux.1.ne hux.1
    exact mem_sdiff.mpr ⟨mem_univ _, hxI⟩
  have hSub : insert q D ⊆ univ \ I := insert_subset (mem_sdiff.mpr ⟨mem_univ _, hqI⟩) hDOut
  have hEx := sum_le_sum_of_subset_of_nonneg (s := insert q D) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hqD] at hEx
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
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLocal := rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_local c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hI hI10 hWidth hRet
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card ≤ 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_near_leaf_ten_omits_hub
end Erdos151.Order67
