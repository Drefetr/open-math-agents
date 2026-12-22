import Order67ThirteenHighTwelveNoEightThreePDExteriorGrades

/-! Eleven anchors cannot retain four low and ten total contacts at a high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_no_eleven_six_high_five_low_nine_total
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 5 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w) : False := by
  let T := I ∩ H
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hI hI11 hRet
  have hEach : ∀ x ∈ T, 2 * bareDegree G x ≤ 18 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_sharp_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLocal := retained_contacts_local_of_successor_cap hwH hI (k := 2) (by omega)
    (fun J hJ hJsize hwJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hwJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card ≤ 6 at hWidth
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  omega

#print axioms rank_twelve_no_eight_no_eleven_six_high_five_low_nine_total
end Erdos151.Order67
