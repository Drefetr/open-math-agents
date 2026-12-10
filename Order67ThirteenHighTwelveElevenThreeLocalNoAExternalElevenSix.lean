import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalTenFiveEleven

/-! Width-six eleven successors of external (10,5) highs are impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_ten_eleven_six_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (huI : u ∉ I) (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 4 ≤ bareContacts G (I \ H) q) (hTotal : 9 ≤ bareContacts G I q)
    (hqH : q ∈ H) : False := by
  let T := I ∩ H
  let B := bareRow G u
  let W := (H \ B).erase u
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hqH hI hI11 hRet
  have hEach : ∀ x ∈ T, 2 * bareDegree G x ≤ 18 + (7 - spokes G H x) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxCap := hUnique x hxH hxu
    have hsCap := hSpokes x hxH
    by_cases hx10 : bareDegree G x = 10
    · have hxB : x ∉ B := fun hh => hNoTen x (mem_inter.mpr ⟨hh, hxH⟩) hx10
      have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
      have hn6 : spokes G H x ≠ 6 := fun he =>
        rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_six c hH hAlpha hSpokes
          huH hu11 hu3 hUnique hNoA hNoTen hxW hx10 he
      omega
    · omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hHigh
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
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card ≤ 6 at hWidth
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 3 at hDelta
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_ten_eleven_six_highs
end Erdos151.Order67
