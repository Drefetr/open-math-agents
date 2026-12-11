import Order67ThirteenHighTwelveNoEightLowTenForcesSixA

/-! Exactly four A anchors force P,V or D,D in the other two high positions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

set_option maxHeartbeats 30000 in
open Classical in
theorem rank_twelve_no_eight_nine_seven_terminal_four_a_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v)
    (hFour : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4) :
    ∃ x y : Fin 67, x ≠ y ∧
      ((J ∩ H) \ (J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = {x,y} ∧
      ((bareDegree G x = 10 ∧ spokes G H x = 5 ∧ bareDegree G y = 8 ∧ spokes G H y = 7) ∨
       (bareDegree G y = 10 ∧ spokes G H y = 5 ∧ bareDegree G x = 8 ∧ spokes G H x = 7) ∨
       (bareDegree G x = 9 ∧ spokes G H x = 6 ∧ bareDegree G y = 9 ∧ spokes G H y = 6)) := by
  let S := J ∩ H
  let A := S.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := S \ A
  have hA4 : A.card = 4 := hFour
  have hS6 : S.card = 6 := hWidth
  have hQ2 : Q.card = 2 := by
    change (S \ A).card = 2
    rw [card_sdiff_of_subset (filter_subset _ _), hA4, hS6]
  obtain ⟨ x, y, hxy, hPair ⟩ := card_eq_two.mp hQ2
  have hxQ : x ∈ Q := by rw [hPair]; simp
  have hyQ : y ∈ Q := by rw [hPair]; simp
  have hxS := (mem_sdiff.mp hxQ).1
  have hyS := (mem_sdiff.mp hyQ).1
  have hxH := (mem_inter.mp hxS).2
  have hyH := (mem_inter.mp hyS).2
  have hxNot : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7) := by
    intro he
    exact (mem_sdiff.mp hxQ).2 (mem_filter.mpr ⟨ hxS, he ⟩)
  have hyNot : ¬ (bareDegree G y = 9 ∧ spokes G H y = 7) := by
    intro he
    exact (mem_sdiff.mp hyQ).2 (mem_filter.mpr ⟨ hyS, he ⟩)
  have hxCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  have hyCap := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hyH
  have hxSpoke := hSpokes x hxH
  have hySpoke := hSpokes y hyH
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hvH hJ hJ11 hRet
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  have hPairDef := sum_le_sum_of_subset_of_nonneg (s := Q) (t := S)
    (f := fun z => 7 - spokes G H z) (sdiff_subset) (by intros; omega)
  rw [hPair] at hPairDef
  simp [hxy] at hPairDef
  have hAsum : (∑ z ∈ A, bareDegree G z) = 36 := by
    calc
      _ = ∑ _z ∈ A, (9 : Nat) := sum_congr rfl (fun z hz => (mem_filter.mp hz).2.1)
      _ = 36 := by simp [hA4]
  have hQsum := sum_sdiff (f := bareDegree G) (show A ⊆ S from filter_subset _ _)
  change (∑ z ∈ Q, bareDegree G z) + (∑ z ∈ A, bareDegree G z) = ∑ z ∈ S, bareDegree G z at hQsum
  rw [hPair] at hQsum
  simp [hxy, hAsum] at hQsum
  have hLow := sum_le_sum (s := J \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hPart := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ J \ H, bareDegree G z) + (∑ z ∈ S, bareDegree G z) = _ at hPart
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hEx := single_le_sum (s := univ \ J) (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hvJ ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hGrades : 18 ≤ bareDegree G x + bareDegree G y := by
    omega
  have hDef : (7 - spokes G H x) + (7 - spokes G H y) ≤ 2 := by omega
  have hx10cap : bareDegree G x = 10 → spokes G H x ≤ 5 := fun he =>
    rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH he
  have hy10cap : bareDegree G y = 10 → spokes G H y ≤ 5 := fun he =>
    rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hyH he
  refine ⟨ x, y, hxy, hPair, ?_ ⟩
  by_cases hx10 : bareDegree G x = 10
  . have hc := hx10cap hx10
    left
    omega
  . by_cases hy10 : bareDegree G y = 10
    . have hc := hy10cap hy10
      right; left
      omega
    . right; right
      omega

#print axioms rank_twelve_no_eight_nine_seven_terminal_four_a_profile
end Erdos151.Order67
