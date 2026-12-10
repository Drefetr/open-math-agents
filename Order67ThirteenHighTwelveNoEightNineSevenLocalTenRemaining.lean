import Order67ThirteenHighTwelveNoEightNineSevenLocalTenCrossingBudget

/-! Exact remaining local-ten type and crossing budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_remaining_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (hKeep : (bareRow G v ∩ H) ⊆ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v) :
    ((I ∩ H).filter (fun x => bareDegree G x = 10)).card = 3 ∧
    (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x = 10), spokes G H x = 5) ∧
    (∀ x ∈ (I ∩ H).filter (fun x => bareDegree G x ≠ 10),
      bareDegree G x = 9 ∧ (spokes G H x = 6 ∨ spokes G H x = 7)) ∧
    (∀ y ∈ H \ I, y ≠ v → 1 ≤ bareContacts G (I ∩ H) y ∧ bareContacts G (I ∩ H) y ≤ 2) := by
  have hThree := rank_twelve_no_eight_nine_seven_local_ten_three_tens c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth hRet hTotal
  refine ⟨ hThree.1, ?_, ?_, ?_ ⟩
  . intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxT).2
    have hxI := (mem_inter.mp hxT).1
    have hx10 := (mem_filter.mp hx).2
    have hxCap := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes hxH hx10
    have hxNot : ¬ spokes G H x ≤ 4 := fun hx4 =>
      rank_twelve_no_eight_nine_seven_local_ten_no_low_ten c hH hAlpha hSpokes
        hvH hv9 hv7 hxH hx10 hx4 hI hLocal hI10 hWidth hxI hKeep hRet hTotal
    omega
  . intro x hx
    have h := hThree.2.2 x hx
    have hs := hSpokes x (mem_inter.mp (mem_filter.mp hx).1).2
    exact ⟨ h.1, by omega ⟩
  . intro y hy hyv
    have hyH := (mem_sdiff.mp hy).1
    have hyI := (mem_sdiff.mp hy).2
    have hc := rank_twelve_no_eight_nine_seven_local_ten_crossing_budget c hH hAlpha hSpokes
      hvH hI hLocal hI10 hWidth hRet hTotal hyH hyI hyv
    exact ⟨ hc.1, hc.2.1 ⟩

#print axioms rank_twelve_no_eight_nine_seven_local_ten_remaining_profile
end Erdos151.Order67
