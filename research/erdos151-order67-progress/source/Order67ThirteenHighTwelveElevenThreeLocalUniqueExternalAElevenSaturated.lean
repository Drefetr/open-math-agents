import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalAFive

/-! A selected low-spoke grade-ten high leaves at most three hub contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_eleven_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u w q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hwH : w ∈ H) (hwu : w ≠ u)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (huJ : u ∉ J)
    (hRet : 5 ≤ bareContacts G (J \ H) w) (hTotal : 7 ≤ bareContacts G J w)
    (hqJ : q ∈ J ∩ H) (hq10 : bareDegree G q = 10) (hq5 : spokes G H q ≤ 5)
    (hHub3 : 3 ≤ bareContacts G J u) :
    ∀ x ∈ (J ∩ H).erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let T := J ∩ H
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hJ hJ11 hRet
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  have hSplit := sum_erase_add T (fun x => 7 - spokes G H x) hqJ
  have hD0 : (∑ x ∈ T.erase q, (7 - spokes G H x)) = 0 := by omega
  have hEach : ∀ x ∈ T.erase q, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := mem_of_mem_erase hx
    have hxJ := (mem_inter.mp hxT).1
    have hxH := (mem_inter.mp hxT).2
    have hxu : x ≠ u := fun he => huJ (he ▸ hxJ)
    have hc := hUnique x hxH hxu
    have hd := single_le_sum (s := T.erase q) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hs := hSpokes x hxH
    by_cases hb : bareDegree G x = 10
    · have ht := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hb
      omega
    · omega
  have hFive : (T.erase q).card = 5 := by
    rw [card_erase_of_mem hqJ]
    change (J ∩ H).card = 6 at hWidth
    omega
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hFive] at hHigh
  have hHighSplit := sum_erase_add T (fun x => bareDegree G x) hqJ
  have hLow := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hwJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) w)
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({w,u} : Finset (Fin 67))) (t := univ \ J)
    (f := fun x => bareContacts G J x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hwu] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  change T.card = 6 at hWidth
  have hSumEq : (∑ x ∈ T.erase q, bareDegree G x) = ∑ _x ∈ T.erase q, 9 := by
    simp only [sum_const, smul_eq_mul, hFive]
    omega
  have hAll9 := (sum_eq_sum_iff_of_le hEach).mp hSumEq
  intro x hx
  have hxT : x ∈ T.erase q := hx
  have hd := single_le_sum (s := T.erase q) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hxT
  have hs := hSpokes x (mem_inter.mp (mem_of_mem_erase hxT)).2
  exact ⟨hAll9 x hxT, by omega⟩

#print axioms rank_twelve_eleven_three_unique_hub_external_a_eleven_saturated
end Erdos151.Order67
