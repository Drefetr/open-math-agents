import Order67ThirteenHighTwelveNoEightNoPAPLocalEleven

/-! The P terminal retains at least two type (8,7) leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_p_a_edges_p_has_two_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x) :
    2 ≤ ((bareRow G p ∩ H).filter (fun z => bareDegree G z = 8 ∧ spokes G H z = 7)).card := by
  let B := bareRow G p ∩ H
  let V := B.filter (fun z => bareDegree G z = 8 ∧ spokes G H z = 7)
  let K := B.filter (fun z => spokes G H z ≤ 6)
  have hA7 := rank_twelve_no_eight_a_grade_ten_no_a_neighbor_forces_seven c hH hAlpha hSpokes
    hpH hp10 hvH hv9 hv7 (hNo p hpH hp10)
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hB5 : B.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change B.card + spokes G H p = bareDegree G p at hc
    omega
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_no_p_a_edges_p_local_eleven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7 hNo
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hpH hJ hJ11 hRet
  let T := J ∩ H
  change (∑ z ∈ T, (7 - spokes G H z)) ≤ 3 at hDelta
  have hKsub : K ⊆ T := by
    intro z hz
    have hzB := (mem_filter.mp hz).1
    exact mem_inter.mpr ⟨hKeep hzB, (mem_inter.mp hzB).2⟩
  have hKcost : ∀ z ∈ K, 1 ≤ 7 - spokes G H z := by
    intro z hz; have := (mem_filter.mp hz).2; omega
  have hKsum := sum_le_sum hKcost
  rw [sum_const, smul_eq_mul, mul_one] at hKsum
  have hDom := sum_le_sum_of_subset_of_nonneg (s := K) (t := T)
    (f := fun z => 7 - spokes G H z) hKsub (by intros; omega)
  have hK3 : K.card ≤ 3 := by omega
  have hRestSub : B \ K ⊆ V := by
    intro z hz
    have hzB := (mem_sdiff.mp hz).1
    have hzNot := (mem_sdiff.mp hz).2
    have hzH := (mem_inter.mp hzB).2
    have hpz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzCap := hSpokes z hzH
    have hz7 : spokes G H z = 7 := by
      have hn : ¬ spokes G H z ≤ 6 := fun he => hzNot (mem_filter.mpr ⟨hzB, he⟩)
      omega
    have hzGrade := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hzNot10 : bareDegree G z ≠ 10 := by
      intro hz10
      have he := rank_twelve_no_eight_no_p_a_edges_unique_grade_ten c hH hAlpha hSpokes
        hpH hp10 hzH hz10 hvH hv9 hv7 hNo
      exact hpz.1.ne he
    have hzNot9 : bareDegree G z ≠ 9 := by
      intro hz9
      have hzA : z ∈ H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7) := mem_filter.mpr ⟨hzH, hz9, hz7⟩
      exact (hNo p hpH hp10 z hzA) hpz
    have hpRow : p ∈ bareRow G z ∩ H := by
      have hzp : Bare G z p := ⟨hpz.1.symm, fun ⟨r, hzr, hpr⟩ => hpz.2 ⟨r, hpr, hzr⟩⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzp⟩, hpH⟩
    have hHighPos : 1 ≤ (bareRow G z ∩ H).card := card_pos.mpr ⟨p, hpRow⟩
    have hCut := (bare_row_cut (G := G) (H := H) z).1
    have hz8 : bareDegree G z = 8 := by omega
    exact mem_filter.mpr ⟨hzB, hz8, hz7⟩
  have hKsubB : K ⊆ B := filter_subset _ _
  have hRest := card_le_card hRestSub
  have hCard := card_sdiff_add_card_inter B K
  rw [inter_eq_right.mpr hKsubB] at hCard
  change 2 ≤ V.card
  omega

#print axioms rank_twelve_no_eight_no_p_a_edges_p_has_two_leaves
end Erdos151.Order67
