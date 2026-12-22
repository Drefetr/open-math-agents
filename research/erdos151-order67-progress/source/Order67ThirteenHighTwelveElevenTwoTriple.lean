import Order67ThirteenHighTwelveElevenTwo

/-! Terminal support forced by a (9,7) neighbor of a rank-twelve (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- A (9,7) high bare neighbor of an (11,2) hub forces all three non-hub
external highs into one local ten, with grade sum at least 28 and total
seven-spoke deficit at most two. -/
theorem rank_twelve_eleven_two_nine_seven_forces_external_triple
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9)
    (hv7 : spokes G H v = 7) :
    let W := (H \ bareRow G u).erase u
    W.card = 3 ∧ G.IsIndepSet W ∧
      28 ≤ ∑ x ∈ W, bareDegree G x ∧ (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 9 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  obtain ⟨I, hI, hLocal, hI10, hIWidth, huI, hRet, hTotal⟩ :=
    rank_twelve_eleven_two_nine_seven_forces_local_ten c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv9 hv7
  have hHighSub : I ∩ H ⊆ H \ B := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxB : x ∉ B := by
      intro hxB
      have hux := (mem_filter.mp hxB).2.1
      exact hI huI hxI hux.ne hux
    exact mem_sdiff.mpr ⟨hxH, hxB⟩
  have hHighEq : I ∩ H = H \ B := eq_of_subset_of_card_le hHighSub (by omega)
  have hEraseEq : (I ∩ H).erase u = W := by rw [hHighEq]
  have hWsub : W ⊆ I := by
    intro x hx
    have hxOut := mem_of_mem_erase hx
    rw [← hHighEq] at hxOut
    exact (mem_inter.mp hxOut).1
  have hWInd : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWsub hx) (hWsub hy) hxy hAdj
  have hBudget := rank_twelve_eleven_two_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu2 hvH hI hLocal hI10 hIWidth huI hRet hTotal
  rw [hEraseEq] at hBudget
  exact ⟨hW3, hWInd, hBudget⟩

#print axioms rank_twelve_eleven_two_nine_seven_forces_external_triple
end Erdos151.Order67
