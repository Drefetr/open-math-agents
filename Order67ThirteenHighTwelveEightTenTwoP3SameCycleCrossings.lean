import Order67ThirteenHighTwelveEightTenTwoP3SameCycleCounts

/-! Each isolate's two nonexclusive lows are saturated by crossings to the two cycles. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H} {u : Fin 67}

theorem SamePairShape.isolate_misses_cycles (s : SamePairShape f u) {w : Fin 67} (hw : w ∈ f.isolateSet) :
    w ∉ s.cycles := by
  intro h
  have hSide (i : Fin 2) (hIn : w ∈ s.sideCycle i) : False := by
    rcases mem_insert.mp hIn with rfl | hp
    · exact (mem_sdiff.mp (s.side_outside i)).2 (mem_sdiff.mp hw).1
    · exact Finset.disjoint_left.mp (f.path_disjoint_isolates i) hp hw
  exact (mem_union.mp h).elim (hSide 0) (hSide 1)

theorem SamePairShape.isolate_low_profile {v w : Fin 67} (s : SamePairShape f u) (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet) (huv : u ≠ v)
    (hA : f.isolateSet = {u,v}) (hEq : exteriorRow (G := G) (H := H) u = exteriorRow (G := G) (H := H) v)
    (K : IsolateProbe f u) (hw : w ∈ f.isolateSet) :
    ∀ l ∈ bareRow G w \ H, l ∉ exclusiveLows G H w → bareContacts G s.cycles l = 4 ∧
      ∀ x ∈ H, x ≠ w → x ∉ s.cycles → ¬ Bare G x l := by
  classical
  let P := eightTenHighs G H
  let Q := exteriorRow (G := G) (H := H) u
  have hPH : P ⊆ H := filter_subset _ _
  have hwP := (mem_sdiff.mp hw).1
  obtain ⟨hwH,hw8,_⟩ := mem_filter.mp hwP
  obtain ⟨L⟩ := f.isolate_probe_exists ctx hH hAlpha hw
  have hSide := (f.isolate_family_support ctx hH hAlpha hu hv huv hA K.indep K.omits K.four K.row K.columns).1 hEq
  have hU := s.isolate_mate_pure ctx hH hAlpha hu hv huv hA hEq
  have hPath := s.side_mate_pure t ctx hH hAlpha h8 hu hv huv hEq
  have hQK : Q ⊆ K.anchors := by
    intro y hy
    change y ∈ exteriorRow u at hy
    exact (mem_inter.mp (mem_sdiff.mp (K.row.symm ▸ hy)).1).1
  have hWQ : exteriorRow (G := G) (H := H) w = Q := by
    rw [hA,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · rfl
    · exact hEq.symm
  have hQ2 : Q.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hu).1 (f.isolates u hu)
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp hQ2
  have haQ : a ∈ Q := by rw [hAB]; exact mem_insert_self _ _
  have hbQ : b ∈ Q := by rw [hAB]; simp
  have hQX : Q ⊆ H \ P := filter_subset _ _
  have hWa : Bare G w a := (mem_filter.mp (show a ∈ exteriorRow (G := G) (H := H) w from hWQ.symm ▸ haQ)).2
  have hWb : Bare G w b := (mem_filter.mp (show b ∈ exteriorRow (G := G) (H := H) w from hWQ.symm ▸ hbQ)).2
  have hSH : s.cycles ⊆ H := by
    have hSub (i : Fin 2) : s.sideCycle i ⊆ H := insert_subset (mem_sdiff.mp (s.side_outside i)).1 ((f.path_subset i).trans hPH)
    exact union_subset (hSub 0) (hSub 1)
  have hPureP (x : Fin 67) (hx : x ∈ P) : PureAt G x := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp hx
    exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
  have hCycleCross (i : Fin 2) (x : Fin 67) (hx : x ∈ s.sideCycle i) : ∃ l ∈ bareRow G w \ H, Bare G x l := by
    have hPure : PureAt G x := (mem_insert.mp hx).elim (fun h => h.symm ▸ (hPath i).2)
      (fun h => hPureP x (f.path_subset i h))
    have hMiss (y : Fin 67) (hy : y ∈ Q) : ¬ G.Adj x y := by
      intro hxy
      rcases mem_insert.mp hx with rfl | hp
      · exact (hU y hy).1.2 ⟨s.side i,hxy,(hPath i).1.1⟩
      · obtain ⟨a,_,rfl⟩ := mem_map.mp hp
        by_cases ha : a = 1
        · subst a
          exact f.middle_has_no_exterior i (hQX hy) (hPure y hxy)
        · have hIn := f.leaves_lookup i a ha
          have hxK := (mem_inter.mp ((hSide.2 i).symm ▸ hIn)).1
          have hNe : f.path i a ≠ y := fun he => (mem_sdiff.mp (hQX hy)).2 (he ▸ f.path_vertex_family i a)
          exact K.indep hxK (hQK hy) hNe hxy
    have hNe (y : Fin 67) (hy : y ∈ Q) : x ≠ y := by
      rintro rfl
      rcases mem_insert.mp hx with rfl | hxP
      · exact s.avoid_pair i hy
      · exact (mem_sdiff.mp (hQX hy)).2 (f.path_subset i hxP)
    have hxH := hSH (show x ∈ s.cycles from by
      fin_cases i
      · exact mem_union_left _ hx
      · exact mem_union_right _ hx)
    obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha hwH hw8
      (mem_sdiff.mp (hQX haQ)).1 (mem_sdiff.mp (hQX hbQ)).1 hxH hab (hNe a haQ) (hNe b hbQ) hWa hWb
      (hMiss a haQ) (hMiss b hbQ)
    exact ⟨l,hl,hPure l hxl⟩
  have hC (x : Fin 67) (hx : x ∈ s.cycles) : ∃ l ∈ bareRow G w \ H, Bare G x l :=
    (mem_union.mp hx).elim (hCycleCross 0 x) (hCycleCross 1 x)
  exact rank_twelve_eight_ten_eight_crossing_lows_nonexclusive ctx hw8 L.six_exclusive hSH
    (s.isolate_misses_cycles hw) s.cycles_card hC

#print axioms SamePairShape.isolate_low_profile
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
