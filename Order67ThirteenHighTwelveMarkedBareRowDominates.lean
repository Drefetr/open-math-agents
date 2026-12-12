import Order67ThirteenHighTwelveAfterIsolationNearMarked

/-! Every marked bare eight-row dominates all vertices. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}

theorem marked_no_low_nine_with_seven_spokes
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hLow : ∀ l ∈ I, l ∉ H) (hSeven : 7 ≤ bareContacts G I u) : False := by
  have hIH : I ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact hLow l (mem_inter.mp hl).1 (mem_inter.mp hl).2
  have hIL : I \ H = I := sdiff_eq_left.mpr (Finset.disjoint_left.mpr hLow)
  have hWidth : (I ∩ H).card + 17 ≤ 2 * I.card := by rw [hIH,card_empty,hI9]; omega
  have hRet : 16 ≤ I.card + bareContacts G (I \ H) u := by rw [hIL,hI9]; omega
  obtain ⟨e,_,hn,hw,_,_,_,_,_⟩ :=
    narrow_near_marked_endpoint ctx hH hAlpha h huH hu8 hI (by omega) hWidth hRet
  have hStep : e.steps = 3 := by have hs := e.size; omega
  have hGrowth := e.high_growth
  rw [hStep,hw,hIH,card_empty] at hGrowth
  omega

theorem marked_bare_row_dominates_all
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (huH : u ∈ H) (hu8 : spokes G H u = 8) :
    ∀ v ∉ ((lows H).filter (Bare G u)),
      ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l := by
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hCLow : ∀ l ∈ C, l ∉ H := fun l hl => (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  intro v hvC
  by_contra! hMiss
  let I := insert v C
  have hI : G.IsIndepSet I := indep_insert_of_misses hC hMiss
  have hI9 : I.card = 9 := by change (insert v C).card = 9; rw [card_insert_of_notMem hvC,hC8]
  have hWidth : (I ∩ H).card ≤ 1 := by
    refine (card_le_card (show I ∩ H ⊆ {v} from ?_)).trans (by simp)
    intro z hz
    obtain ⟨hzI,hzH⟩ := mem_inter.mp hz
    exact mem_singleton.mpr ((mem_insert.mp hzI).resolve_right (fun hzC => hCLow z hzC hzH))
  have hCsub : C ⊆ I \ H := by
    intro l hl
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hl,hCLow l hl⟩
  have hContacts : 8 ≤ bareContacts G (I \ H) u := by
    have hh := card_le_card (filter_subset_filter (Bare G u) hCsub)
    have hCbare : C.filter (Bare G u) = C := filter_eq_self.mpr (fun l hl => (mem_filter.mp hl).2)
    rw [hCbare,hC8] at hh
    exact hh
  have hW : (I ∩ H).card + 17 ≤ 2 * I.card := by omega
  have hR : 16 ≤ I.card + bareContacts G (I \ H) u := by omega
  obtain ⟨e,_,hn,_,_,hRet,_,_,_⟩ :=
    narrow_near_marked_endpoint ctx hH hAlpha h huH hu8 hI (by omega) hW hR
  have hStep : e.steps = 3 := by have hs := e.size; omega
  have hKeep := e.retains_contacts C (hCsub.trans sdiff_subset)
  have hRetLe : (C ∩ e.J).card ≤ e.retainedLow u := by
    apply card_le_card
    intro l hl
    obtain ⟨hlC,hlJ⟩ := mem_inter.mp hl
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlJ,hCLow l hlC⟩,(mem_filter.mp hlC).2⟩
  omega

#print axioms marked_no_low_nine_with_seven_spokes
#print axioms marked_bare_row_dominates_all
end Erdos151.Order67.AfterIsolation
