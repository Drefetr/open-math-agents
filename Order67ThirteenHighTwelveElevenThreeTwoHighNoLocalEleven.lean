import Order67ThirteenHighTwelveElevenThreeTwoHighNoLocalTen

/-! Eleven probes with six or fewer highs cannot retain five low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_two_high_no_eleven_six_highs_five_low
    {G : SimpleGraph (Fin 67)} {H J I : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqH : q ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hRet : 5 ≤ bareContacts G (I \ H) q)
    (hTotal : 7 ≤ bareContacts G I q) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let T := I ∩ H
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : (B ∩ H).card = 8 := hSat.1
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hqH hI hI11 hRet
  have huI : u ∉ I := by
    intro huI
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 8 + (if x ∈ W then 1 else 0) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    by_cases hxW : x ∈ W
    · have hh := rank_twelve_eleven_three_two_high_grade_cap_away_from_hub c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep hxH hxu
      simp [hxW, hh]
    · have hxB : x ∈ B := by
        by_contra hn
        exact hxW (mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩)
      have hh := rank_twelve_eleven_three_two_high_old_highs_are_eight_seven c hH hAlpha hSpokes
        huH hu11 hu3 hJ hStep (mem_inter.mpr ⟨hxB, hxH⟩)
      simp [hxW, hh.1]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hWC : (T.filter (· ∈ W)).card ≤ 4 := by
    have hs : T.filter (· ∈ W) ⊆ W := fun x hx => (mem_filter.mp hx).2
    have hh := card_le_card hs
    omega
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
  omega

#print axioms rank_twelve_eleven_three_two_high_no_eleven_six_highs_five_low
end Erdos151.Order67
