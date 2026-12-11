import Order67ThirteenHighElevenMultipleHubThreeFourOverlapSix
/-! The two additional highs in a common-A successor have seven spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical in
theorem rank_eleven_three_four_common_A_successor_extras_seven_with_step
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q))
    (hs7 : spokes G H s = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryEnlargementStep G (bareRow G s) J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      (J ∩ H).card = 4 ∧ p ∈ J ∧ q ∈ J ∧
      ∀ x ∈ J ∩ H, x ≠ p → x ≠ q → spokes G H x = 7 := by
  have hsH := (mem_filter.mp (mem_filter.mp hs).1).1
  have hps := (mem_filter.mp (mem_filter.mp hs).1).2
  have hqs := (mem_filter.mp hs).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  have hs9 := rank_eleven_common_seven_spoke_grade_nine c hH hAlpha hpH hp11 hqH hpq hs hs7
  obtain ⟨J,hJ,hStep,hLocal,hJ10,hJ4,hpJ,hqJ,hDef⟩ :=
    rank_eleven_common_nine_seven_local_ten_successor c hH hAlpha hsH hs9 hs7 hpH (by omega) hsp hqH hsq hpq
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  refine ⟨J,hJ,hStep,hLocal,hJ10,hJ4,hpJ,hqJ,?_⟩
  intro x hx hxp hxq
  have hpJH : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
  have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,hqH⟩
  have hTriple : ({x,p,q} : Finset (Fin 67)) ⊆ J ∩ H := by simp [insert_subset_iff,hx,hpJH,hqJH]
  have hSum := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hTriple (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ ({x,p,q} : Finset (Fin 67)), (7 - spokes G H x)) ≤ sevenDeficit G H J at hSum
  simp [hxp,hxq,hpq,hp3,hq4] at hSum
  have hxH := (mem_inter.mp hx).2
  have hCap : spokes G H x ≤ 7 := by
    have hh := c.spokesCap x hxH
    by_contra hn
    have hi : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,by omega⟩⟩
    omega
  omega
#print axioms rank_eleven_three_four_common_A_successor_extras_seven_with_step
end Erdos151.Order67
