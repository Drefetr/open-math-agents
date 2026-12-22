import Order67ThirteenHighTwelveNoEightThreePSixHighLowFive

/-! Six-high eleven sets cannot retain five grade-nine-or-less high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_no_eleven_six_high_keep_five_old
    {G : SimpleGraph (Fin 67)} {H I X : Finset (Fin 67)} {w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hwH : w ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6)
    (hRet : 4 ≤ bareContacts G (I \ H) w) (hTotal : 9 ≤ bareContacts G I w)
    (hXsub : X ⊆ I ∩ H) (hX5 : X.card = 5)
    (hXgrade : ∀ x ∈ X, bareDegree G x ≤ 9) : False := by
  let S := I ∩ H
  let Y := S \ X
  have hYgrade : ∀ y ∈ Y, bareDegree G y ≤ 10 := by
    intro y hy
    have hyS := (mem_sdiff.mp hy).1
    exact rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (mem_inter.mp hyS).2
  have hOld := sum_le_sum hXgrade
  rw [sum_const, smul_eq_mul, hX5] at hOld
  have hNew := sum_le_sum hYgrade
  rw [sum_const, smul_eq_mul] at hNew
  have hYcard : Y.card + X.card = S.card := by
    change (S \ X).card + X.card = S.card
    exact card_sdiff_add_card_eq_card hXsub
  have hHighPart := sum_sdiff (f := bareDegree G) hXsub
  change (∑ y ∈ Y, bareDegree G y) + (∑ x ∈ X, bareDegree G x) = _ at hHighPart
  change (∑ y ∈ Y, bareDegree G y) + (∑ x ∈ X, bareDegree G x) = ∑ x ∈ S, bareDegree G x at hHighPart
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLocal := retained_contacts_local_of_successor_cap hwH hI (k := 2) (by omega)
    (fun J hJ hJsize hwJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hwJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change S.card ≤ 6 at hWidth
  omega

#print axioms rank_twelve_no_eight_no_eleven_six_high_keep_five_old
end Erdos151.Order67
