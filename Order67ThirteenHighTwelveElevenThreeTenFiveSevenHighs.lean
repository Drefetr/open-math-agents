import Order67ThirteenHighTwelveElevenThreeTenFiveGradeCap

/-! The local eleven successor has exactly seven high anchors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card omitted_of_positive_low_contacts)

open Classical in
/-- A local eleven successor of the (10,5) omission has exactly seven highs. -/
theorem rank_twelve_eleven_three_one_new_high_ten_five_eleven_seven_highs
    {G : SimpleGraph (Fin 67)} {H J K : Finset (Fin 67)} {u q w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hNew : ((J ∩ H) \ bareRow G u).card ≤ 1)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u)
    (hwW : w ∈ (H \ bareRow G u).erase u) (hwJ : w ∉ J)
    (hw10 : bareDegree G w = 10) (hw5 : spokes G H w = 5)
    (hK : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hK11 : K.card = 11)
    (hRet : 4 ≤ bareContacts G (K \ H) w)
    (hStepK : OrdinaryEnlargementStep G (bareRow G w) K) : (K ∩ H).card = 7 := by
  let C := bareRow G w
  let T := K ∩ H
  have hOld := rank_twelve_eleven_three_one_new_high_large_omission_successor_retains_three c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hK hStepK
  have huK := hOld.2
  have hwK := omitted_of_positive_low_contacts (H := H) hK (by omega : 0 < bareContacts G (K \ H) w)
  have hHigh := sum_le_sum (s := T) (show ∀ x ∈ T, bareDegree G x ≤ 9 from by
    intro x hx
    have hxK := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huK (he ▸ hxK)
    have hxw : x ≠ w := fun he => hwK (he ▸ hxK)
    exact rank_twelve_eleven_three_one_new_high_grade_le_nine_away_from_two c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ (by omega) hxH hxu hxw)
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := K \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter K H
  change (K \ H).card + T.card = K.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ K \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hLost : (C \ K).card ≤ 1 := hStepK.lost
  have hCut := card_sdiff_add_card_inter C K
  have hKeep : 9 ≤ (C ∩ K).card := by omega
  have hSub : C ∩ K ⊆ K.filter (Bare G w) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hContacts : 9 ≤ bareContacts G K w := by
    have hh := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G K w at hh
    omega
  have hEx := single_le_sum (s := univ \ K) (f := fun x => bareContacts G K x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hwK⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  change (∑ x ∈ K, bareDegree G x) = effective G K + _ at hRaw
  have hFloor : 74 ≤ effective G K := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal hK11
  have hLow4 : 4 ≤ (K \ H).card := by
    have hh := card_le_card (filter_subset (Bare G w) (K \ H))
    change bareContacts G (K \ H) w ≤ (K \ H).card at hh
    omega
  change T.card = 7
  omega

#print axioms rank_twelve_eleven_three_one_new_high_ten_five_eleven_seven_highs
end Erdos151.Order67
