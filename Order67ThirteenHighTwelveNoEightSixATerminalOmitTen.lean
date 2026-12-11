import Order67ThirteenHighTwelveNoEightSixASixHighNeighbors

/-! A grade-ten high is omitted from every six-A terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_terminal_omits_grade_ten
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hKeep : (bareRow G v ∩ H) ⊆ J)
    (hRet : 5 ≤ bareContacts G (J \ H) v) (hTotal : 7 ≤ bareContacts G J v) :
    p ∉ J ∧ ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G v ∩ H
  let T := J ∩ H
  let X := J ∩ A
  have hvA : v ∈ A := mem_filter.mpr ⟨hvH, hv9, hv7⟩
  have hAind := rank_twelve_no_eight_six_a_independent c hH hAlpha hSpokes hA6
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes hvH hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z; simp [X, A, and_assoc]
  rw [hEq] at hFour
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hBsub : B ⊆ T := by intro z hz; exact mem_inter.mpr ⟨hKeep hz, (mem_inter.mp hz).2⟩
  have hXsub : X ⊆ T := by
    intro z hz; exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
  have hDisj : Disjoint B X := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzX
    have hvz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzA := (mem_inter.mp hzX).2
    exact (hAind (by simpa [A] using hvA) (by simpa [A] using hzA) hvz.1.ne) hvz.1
  have hUnionSub : B ∪ X ⊆ T := union_subset hBsub hXsub
  have hc := card_le_card hUnionSub
  rw [card_union_of_disjoint hDisj, hB2] at hc
  change T.card = 6 at hWidth
  have hX4 : X.card = 4 := by omega
  have hUnionCard : (B ∪ X).card = 6 := by rw [card_union_of_disjoint hDisj, hB2, hX4]
  have hTEq : T = B ∪ X := (eq_of_subset_of_card_le hUnionSub (by omega)).symm
  have hpJ : p ∉ J := by
    intro hpJ
    have hpT : p ∈ T := mem_inter.mpr ⟨hpJ, hpH⟩
    rw [hTEq] at hpT
    rcases mem_union.mp hpT with hpB | hpX
    . have hpD := rank_twelve_no_eight_six_a_high_neighbors_are_d c hH hAlpha hSpokes hA6 hvH hv9 hv7 p hpB
      omega
    . have hp9 := (mem_filter.mp (mem_inter.mp hpX).2).2.1
      omega
  exact ⟨hpJ, by rw [hEq, hX4]⟩

#print axioms rank_twelve_no_eight_six_a_terminal_omits_grade_ten
end Erdos151.Order67
