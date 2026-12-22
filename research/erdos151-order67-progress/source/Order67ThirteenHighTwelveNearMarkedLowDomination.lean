import Order67ThirteenHighTwelveAfterIsolationNearMarked

/-! A near-marked independent low eight dominates all low outsiders. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {u : Fin 67}

theorem near_marked_low_eight_dominates_lows
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hLow : ∀ l ∈ C, l ∉ H)
    (hSeven : 7 ≤ bareContacts G C u) :
    ∀ q ∈ lows H \ C, ∃ l ∈ C, G.Adj q l := by
  intro q hq
  obtain ⟨hqL,hqC⟩ := mem_sdiff.mp hq
  have hqH : q ∉ H := (mem_sdiff.mp hqL).2
  by_contra! hMiss
  let I := insert q C
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI9 : I.card = 9 := by change (insert q C).card = 9; rw [card_insert_of_notMem hqC,hC8]
  have hILow : ∀ l ∈ I, l ∉ H := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hlC
    · exact hqH
    · exact hLow l hlC
  have hIH : I ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact hILow l (mem_inter.mp hl).1 (mem_inter.mp hl).2
  have hIL : I \ H = I := sdiff_eq_left.mpr (disjoint_left.mpr fun l hlI hlH => hILow l hlI hlH)
  have hContacts : bareContacts G C u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ (subset_insert _ _))
  have hWidth : (I ∩ H).card + 17 ≤ 2 * I.card := by rw [hIH,card_empty,hI9]; omega
  have hRet : 16 ≤ I.card + bareContacts G (I \ H) u := by rw [hIL,hI9]; omega
  obtain ⟨e,_,hn,hw,_,_,_,_,_⟩ :=
    narrow_near_marked_endpoint ctx hH hAlpha h huH hu8 hI (by omega) hWidth hRet
  have hStep : e.steps = 3 := by have hs := e.size; omega
  have hGrowth := e.high_growth
  rw [hIH,card_empty,hStep,hw] at hGrowth
  omega

#print axioms near_marked_low_eight_dominates_lows
end Erdos151.Order67.AfterIsolation
