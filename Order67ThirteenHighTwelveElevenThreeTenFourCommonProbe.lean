import Order67ThirteenHighTwelveElevenThreeTenFourProbeUnique

/-! Each old high has a local ten with a common selected high set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_one_new_high_ten_four_common_probe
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
      6 ≤ bareContacts G (I \ H) z ∧ 8 ≤ bareContacts G I z := by
  have hzProfile := rank_twelve_eleven_three_one_new_high_ten_four_old_highs_are_nine_seven c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hz
  have huz := (mem_filter.mp (mem_inter.mp hz).1).2
  obtain ⟨I, hI, hLocal, hI10, hIWidth, huI, hKeep, hRet, hTotal⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten c hH hAlpha hSpokes
      huH hu11 hu3 (mem_inter.mp hz).2 huz hzProfile.1 hzProfile.2
  let B := bareRow G u
  let T := (I ∩ H).erase u
  have huIH : u ∈ I ∩ H := mem_inter.mpr ⟨huI, huH⟩
  have hT3 : T.card = 3 := by change ((I ∩ H).erase u).card = 3; rw [card_erase_of_mem huIH, hIWidth]
  have hTsubI : T ⊆ I := fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).1
  have hTind : G.IsIndepSet T := fun x hx y hy hxy hAdj => hI (hTsubI hx) (hTsubI hy) hxy hAdj
  have hTsub : T ⊆ (H \ B).erase u := by
    intro x hx
    have hxu := ne_of_mem_erase hx
    have hxIH := mem_of_mem_erase hx
    have hxI := (mem_inter.mp hxIH).1
    have hxH := (mem_inter.mp hxIH).2
    have hxB : x ∉ B := by
      intro hxB
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
  have hBudget := rank_twelve_eleven_three_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu3 (mem_inter.mp hz).2 hI hLocal hI10 hIWidth huI hRet hTotal
  have hUnique := rank_twelve_eleven_three_one_new_high_ten_four_probe_triple_unique c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hNew hqJ hqH hqB hwW hwJ hw10 hw4 hT3 hTind hTsub hBudget.1
  have hEq : I ∩ H = insert u (((H \ bareRow G u).erase u) \ J) := by
    rw [← hUnique]
    exact (insert_erase huIH).symm
  exact ⟨I, hI, hLocal, hI10, hEq, hRet, hTotal⟩

#print axioms rank_twelve_eleven_three_one_new_high_ten_four_common_probe
end Erdos151.Order67
