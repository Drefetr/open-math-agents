import Order67ThirteenHighTwelveElevenThreeTenFourTightProbe

/-! Each common probe spends excess only at its old high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_common_probe_excess_only
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q w z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw4 : spokes G H w = 4)
    (hz : z ∈ bareRow G u ∩ H) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 10 ∧
      I ∩ H = insert u (((H \ bareRow G u).erase u) \ J) ∧
      6 ≤ bareContacts G (I \ H) z ∧
      (∀ y ∉ I, y ≠ z → bareContacts G I y ≤ 2) := by
  obtain ⟨I, hI, hLocal, hI10, hHighSet, hRet, hTotal⟩ :=
    rank_twelve_eleven_three_one_new_high_ten_four_common_probe c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hz
  let O := ((H \ bareRow G u).erase u) \ J
  have hLow6 : 6 ≤ (I \ H).card := by
    have hh := card_le_card (filter_subset (Bare G z) (I \ H))
    change bareContacts G (I \ H) z ≤ (I \ H).card at hh
    omega
  have hCards := card_sdiff_add_card_inter I H
  have hWidth4 : (I ∩ H).card = 4 := by
    by_contra hn
    have hWidth : (I ∩ H).card ≤ 3 := by omega
    exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
      (mem_inter.mp hz).2 hI hLocal hI10 hWidth hRet hTotal
  have huO : u ∉ O := fun h => (ne_of_mem_erase (mem_sdiff.mp h).1) rfl
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwW, hwJ⟩
  have hO3 : O.card = 3 := by
    change I ∩ H = insert u O at hHighSet
    rw [hHighSet, card_insert_of_notMem huO] at hWidth4
    omega
  have hOE2 : (O.erase w).card = 2 := by rw [card_erase_of_mem hwO, hO3]
  have hEach : ∀ x ∈ O.erase w, bareDegree G x ≤ 9 := by
    intro x hx
    have hxO := mem_of_mem_erase hx
    have hxW := (mem_sdiff.mp hxO).1
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    exact rank_twelve_eleven_three_one_new_high_grade_le_nine_away_from_two c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hxH (ne_of_mem_erase hxW) (ne_of_mem_erase hx)
  have hSmall := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hOE2] at hSmall
  have hErase := sum_erase_add O (fun x => bareDegree G x) hwO
  have hSumO : (∑ x ∈ O, bareDegree G x) ≤ 28 := by omega
  have hHigh : (∑ x ∈ I ∩ H, bareDegree G x) ≤ 39 := by
    change I ∩ H = insert u O at hHighSet
    rw [hHighSet, sum_insert huO]
    omega
  have hOther := rank_twelve_local_ten_high_sum_39_excess_only_at_probe c hI hLocal hI10 hWidth4 hHigh
    (by omega) hTotal
  exact ⟨I, hI, hLocal, hI10, hHighSet, hRet, hOther⟩

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_common_probe_excess_only
end Erdos151.Order67
