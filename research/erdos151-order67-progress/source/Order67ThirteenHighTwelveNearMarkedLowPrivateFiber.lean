import Order67ThirteenHighTwelveNearMarkedLowNineImpossible

/-! Every low-private fiber of the near-marked low eight is a clique. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {u v a x y : Fin 67}

theorem near_marked_low_private_pair_adjacent
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hLow : ∀ l ∈ C, l ∉ H)
    (hSeven : 7 ≤ bareContacts G C u)
    (ha : a ∈ C) (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
    (hxLow : x ∉ H) (hyLow : y ∉ H) (hxy : x ≠ y) : G.Adj x y := by
  by_contra hNotAdj
  let I := insert x (insert y (C.erase a))
  have hErase : G.IsIndepSet (C.erase a) := fun _ hz _ ht => hC (mem_of_mem_erase hz) (mem_of_mem_erase ht)
  have hY : G.IsIndepSet (↑(insert y (C.erase a) : Finset (Fin 67)) : Set (Fin 67)) :=
    indep_insert_of_misses hErase (fun z hz => hy.2.2 z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  have hI : G.IsIndepSet I := indep_insert_of_misses hY (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hNotAdj
    · exact hx.2.2 z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  have hxOut : x ∉ insert y (C.erase a) := by simp [hxy,hx.1]
  have hyOut : y ∉ C.erase a := fun hz => hy.1 (mem_of_mem_erase hz)
  have hI9 : I.card = 9 := by
    change (insert x (insert y (C.erase a))).card = 9
    rw [card_insert_of_notMem hxOut,card_insert_of_notMem hyOut,card_erase_of_mem ha,hC8]
  have hILow : ∀ l ∈ I, l ∉ H := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hxLow
    rcases mem_insert.mp hl with rfl | hl
    · exact hyLow
    · exact hLow l (mem_of_mem_erase hl)
  have hSub : C.erase a ⊆ I := fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)
  have hRet : bareContacts G C u ≤ bareContacts G I u + 1 := by
    have hh : bareContacts G (C.erase a) u ≤ bareContacts G I u :=
      card_le_card (filter_subset_filter _ hSub)
    have he : bareContacts G C u ≤ bareContacts G (C.erase a) u + 1 := by
      change (C.filter (Bare G u)).card ≤ ((C.erase a).filter (Bare G u)).card + 1
      rw [filter_erase]
      by_cases haB : a ∈ C.filter (Bare G u)
      · rw [card_erase_of_mem haB]; omega
      · rw [erase_eq_of_notMem haB]; omega
    omega
  have hSix : 6 ≤ bareContacts G I u := by omega
  exact near_marked_low_nine_six_spokes_impossible ctx hH hAlpha h hGrade huH hu8 hI hI9 hILow hSix

#print axioms near_marked_low_private_pair_adjacent
end Erdos151.Order67.AfterIsolation
