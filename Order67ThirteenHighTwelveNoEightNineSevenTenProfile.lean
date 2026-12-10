import Order67ThirteenHighTwelveNoEightNineSevenTenBudget

/-! The marked ten has types (10,4), two (10,5), and one (9,7). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : spokes G H u ≤ 4)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (huI : u ∈ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) :
    spokes G H u = 4 ∧
    (∀ x ∈ ((I ∩ H).filter (fun x => bareDegree G x = 10)).erase u, spokes G H x = 5) ∧
    (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10),
      bareDegree G x = 9 ∧ spokes G H x = 7) := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  let Z := T \ P
  have hBud := rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_budget c hH hAlpha hSpokes
    hvH huH hu10 hu4 hI hLocal hI10 hWidth huI hRet hTotal
  change (∑ x ∈ T, (7 - spokes G H x)) = 7 ∧ P.card = 3 ∧ _ at hBud
  have huT : u ∈ T := mem_inter.mpr ⟨ huI, huH ⟩
  have huP : u ∈ P := mem_filter.mpr ⟨ huT, hu10 ⟩
  have hPsub : P ⊆ T := filter_subset _ _
  have hPminus : (P.erase u).card = 2 := by rw [card_erase_of_mem huP, hBud.2.1]
  have hEach : ∀ x ∈ P.erase u, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxP := mem_of_mem_erase hx
    have hxT := (mem_filter.mp hxP).1
    have hx10 := (mem_filter.mp hxP).2
    have hc := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes (mem_inter.mp hxT).2 hx10
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hPminus] at hSum
  have hDom := sum_le_sum_of_subset_of_nonneg (s := P.erase u) (t := T.erase u)
    (f := fun x => 7 - spokes G H x) (erase_subset_erase _ hPsub) (by intros; omega)
  have hSplit := sum_erase_add T (fun x => 7 - spokes G H x) huT
  have hMinusEq : (∑ x ∈ P.erase u, (7 - spokes G H x)) = 4 := by omega
  have hEq : (∑ x ∈ P.erase u, (2 : Nat)) = ∑ x ∈ P.erase u, (7 - spokes G H x) := by
    simp [hPminus, hMinusEq]
  have hPoint := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hP5 : ∀ x ∈ P.erase u, spokes G H x = 5 := by
    intro x hx
    have hxT := (mem_filter.mp (mem_of_mem_erase hx)).1
    have hs := hSpokes x (mem_inter.mp hxT).2
    have hh := hPoint x hx
    omega
  have hPSplit := sum_erase_add P (fun x => 7 - spokes G H x) huP
  have hPdelta : (∑ x ∈ P, (7 - spokes G H x)) = 7 := by omega
  have hZsplit := sum_sdiff (f := fun x => 7 - spokes G H x) hPsub
  change (∑ x ∈ Z, (7 - spokes G H x)) + (∑ x ∈ P, (7 - spokes G H x)) = _ at hZsplit
  have hZdelta : (∑ x ∈ Z, (7 - spokes G H x)) = 0 := by omega
  have hZ7 : ∀ x ∈ Z, spokes G H x = 7 := by
    intro x hx
    have hd := single_le_sum (s := Z) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hx
    have hxT := (mem_sdiff.mp hx).1
    have hs := hSpokes x (mem_inter.mp hxT).2
    omega
  have hZ1 : Z.card = 1 := by
    have hc := card_sdiff_add_card_inter T P
    have he : T ∩ P = P := inter_eq_right.mpr hPsub
    rw [he, hBud.2.1] at hc
    change Z.card + 3 = T.card at hc
    change T.card = 4 at hWidth
    omega
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvI ⟩)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hPgrade : (∑ x ∈ P, bareDegree G x) = 30 := by
    calc
      _ = ∑ _x ∈ P, (10 : Nat) := sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
      _ = 30 := by simp [hBud.2.1]
  have hGradeSplit := sum_sdiff (f := fun x => bareDegree G x) hPsub
  change (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ P, bareDegree G x) = _ at hGradeSplit
  have hZgrade : ∀ x ∈ Z, bareDegree G x ≤ 9 := by
    intro x hx
    have hxT := (mem_sdiff.mp hx).1
    have hxP := (mem_sdiff.mp hx).2
    have hxH := (mem_inter.mp hxT).2
    have hc := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
    have hn : bareDegree G x ≠ 10 := fun he => hxP (mem_filter.mpr ⟨ hxT, he ⟩)
    omega
  have hZsum := sum_le_sum hZgrade
  rw [sum_const, smul_eq_mul, hZ1] at hZsum
  change T.card = 4 at hWidth
  have hZeq : (∑ x ∈ Z, bareDegree G x) = ∑ _x ∈ Z, (9 : Nat) := by
    simp only [sum_const, smul_eq_mul, hZ1]
    omega
  have hZpoint := (sum_eq_sum_iff_of_le hZgrade).mp hZeq
  refine ⟨ hBud.2.2, hP5, ?_ ⟩
  intro x hx
  have hxT := (mem_filter.mp hx).1
  have hxNot := (mem_filter.mp hx).2
  have hxZ : x ∈ Z := mem_sdiff.mpr ⟨ hxT, fun hp => hxNot (mem_filter.mp hp).2 ⟩
  exact ⟨ hZpoint x hxZ, hZ7 x hxZ ⟩

#print axioms rank_twelve_no_eight_nine_seven_ten_low_spoke_ten_profile
end Erdos151.Order67
