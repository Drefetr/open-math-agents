import Order67ThirteenHighTwelveEightTenTwoP3DistinctGeometry
import Order67ThirteenHighTwelveEightTenFiveChain

/-! Disjoint isolate pairs force a five-high alternating chain into two low spokes. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

theorem distinct_isolate_pairs_impossible (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v : Fin 67} (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet)
    (huv : u ≠ v) (hA : f.isolateSet = {u,v})
    (hDisj : Disjoint (exteriorRow (G := G) (H := H) u) (exteriorRow (G := G) (H := H) v)) : False := by
  classical
  let P := eightTenHighs G H
  let Q := exteriorRow (G := G) (H := H) u
  let R := exteriorRow (G := G) (H := H) v
  let X := H \ P
  have hPH : P ⊆ H := filter_subset _ _
  have hQX : Q ⊆ X := filter_subset _ _
  have hRX : R ⊆ X := filter_subset _ _
  obtain ⟨K⟩ := f.isolate_probe_exists ctx hH hAlpha hu
  obtain ⟨L⟩ := f.isolate_probe_exists ctx hH hAlpha hv
  obtain ⟨i,j,⟨a⟩,⟨b⟩,hIJ,hvK,hKJ⟩ := distinct_probe_geometry t ctx hH hAlpha h8 hu hv huv hA K L hDisj
  have hQU : Q.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hu).1 (f.isolates u hu)
  have hRV : R.card = 2 := rank_twelve_eight_ten_isolate_neighbor_pair_card (mem_sdiff.mp hv).1 (f.isolates v hv)
  have hX5 : X.card = 5 := by change (H \ P).card = _; rw [card_sdiff_of_subset hPH,hH,h8]
  have hZ : (X \ (Q ∪ R)).card = 1 := by
    rw [card_sdiff_of_subset (union_subset hQX hRX),hX5,card_union_of_disjoint hDisj,hQU,hRV]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X \ (Q ∪ R)).card by rw [hZ]; decide)
  obtain ⟨hzX,hzNot⟩ := mem_sdiff.mp hz
  have hzP := disjoint_pairs_residual_misses a b hIJ hA hz
  have huz : ¬ Bare G u z := fun h => hzNot (mem_union_left _ (mem_filter.mpr ⟨hzX,h⟩))
  have hvz : ¬ Bare G v z := fun h => hzNot (mem_union_right _ (mem_filter.mpr ⟨hzX,h⟩))
  have hQP := rank_twelve_eight_ten_isolate_pure_residual_pair ctx hH hAlpha (mem_sdiff.mp hu).1
    (f.isolates u hu) hzX huz hzP (a.each_mate_two hu)
  have hRP := rank_twelve_eight_ten_isolate_pure_residual_pair ctx hH hAlpha (mem_sdiff.mp hv).1
    (f.isolates v hv) hzX hvz hzP (b.each_mate_two hv)
  have hbR : b.first ∈ R := by
    change b.first ∈ exteriorRow (G := G) (H := H) v
    rw [b.isolate_row]
    exact mem_insert_self _ _
  have hb0 : Bare G (f.path j 0) b.first := (mem_filter.mp (show b.first ∈ exteriorRow (G := G) (H := H) (f.path j 0) by
    rw [b.first_row]; exact mem_singleton_self _)).2
  have hbV : Bare G v b.first := (mem_filter.mp hbR).2
  have hVP := (mem_sdiff.mp hv).1
  have hUV (x : Fin 3) : v ≠ f.path j x := fun h =>
    Finset.disjoint_left.mp (f.path_disjoint_isolates j) (mem_map.mpr ⟨x,mem_univ _,h.symm⟩) hv
  have hXb (x : Fin 3) : b.first ≠ f.path j x := fun h =>
    (mem_sdiff.mp (hRX hbR)).2 (h.symm ▸ f.path_vertex_family j x)
  have hVb : v ≠ b.first := fun h => (mem_sdiff.mp (hRX hbR)).2 (h ▸ hVP)
  let lbl : Fin 5 → Fin 67 := ![v,b.first,f.path j 0,f.path j 1,f.path j 2]
  have hInj : Function.Injective lbl := by
    have hVU (x : Fin 3) := (hUV x).symm
    have hBX (x : Fin 3) := (hXb x).symm
    have hBV := hVb.symm
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [lbl]
  let chain : Fin 5 ↪ Fin 67 := ⟨lbl,hInj⟩
  have hSel0 : f.path j 0 ∈ K.anchors := by
    have h : f.path j 0 ∈ f.leaves j := f.leaves_lookup j 0 (by decide)
    exact (mem_inter.mp (hKJ.symm ▸ h)).1
  have hSel2 : f.path j 2 ∈ K.anchors := by
    have h : f.path j 2 ∈ f.leaves j := f.leaves_lookup j 2 (by decide)
    exact (mem_inter.mp (hKJ.symm ▸ h)).1
  have hChainSelected : ({0,2,4} : Finset (Fin 5)).map chain ⊆ K.anchors := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    have hk' : k = 0 ∨ k = 2 ∨ k = 4 := by simpa using hk
    rcases hk' with rfl | rfl | rfl
    · exact hvK
    · exact hSel0
    · exact hSel2
  have hEdge (x y : Fin 5) (h : y.val = x.val + 1) : Bare G (chain x) (chain y) := by
    fin_cases x <;> fin_cases y <;> norm_num at h
    · exact hbV
    · exact flipBare hb0
    · exact (f.path_adjacency j 0 1).mpr (Or.inr ⟨by decide,rfl⟩)
    · exact (f.path_adjacency j 1 2).mpr (Or.inl ⟨rfl,by decide⟩)
  have hChainH (k : Fin 5) : chain k ∈ H := by
    fin_cases k
    · exact hPH hVP
    · exact (mem_sdiff.mp (hRX hbR)).1
    · exact hPH (f.path_vertex_family j 0)
    · exact hPH (f.path_vertex_family j 1)
    · exact hPH (f.path_vertex_family j 2)
  have hChainNe (k : Fin 5) : chain k ≠ u := by
    have hNu (a : Fin 3) : f.path j a ≠ u := fun h =>
      Finset.disjoint_left.mp (f.path_disjoint_isolates j) (mem_map.mpr ⟨a,mem_univ _,h⟩) hu
    fin_cases k
    · exact huv.symm
    · intro h
      change b.first = u at h
      exact (mem_sdiff.mp (hRX hbR)).2 (h.symm ▸ (mem_sdiff.mp hu).1)
    · exact hNu 0
    · exact hNu 1
    · exact hNu 2
  have hQsub : Q ⊆ K.anchors := fun x hx => by
    change x ∈ exteriorRow (G := G) (H := H) u at hx
    exact (mem_inter.mp (mem_sdiff.mp (K.row.symm ▸ hx)).1).1
  have hQmiss (k : Fin 5) (y : Fin 67) (hy : y ∈ Q) : ¬ G.Adj (chain k) y := by
    have hyK := hQsub hy
    have hKNo (x : Fin 67) (hx : x ∈ K.anchors) (hne : x ≠ y) : ¬ G.Adj x y := K.indep hx hyK hne
    have hSelNe (x : Fin 67) (hx : x ∈ P) : x ≠ y := fun he => (mem_sdiff.mp (hQX hy)).2 (he ▸ hx)
    fin_cases k
    · exact hKNo v hvK (hSelNe v hVP)
    · exact fun h => (hQP y hy).1.2 ⟨b.first,h,(hRP b.first hbR).1.1⟩
    · exact hKNo (f.path j 0) hSel0 (hSelNe _ (f.path_vertex_family j 0))
    · intro h
      obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp (f.path_vertex_family j 1)
      exact f.middle_has_no_exterior j (hQX hy) (rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8 y h)
    · exact hKNo (f.path j 2) hSel2 (hSelNe _ (f.path_vertex_family j 2))
  have hPure (k : Fin 5) : PureAt G (chain k) := by
    have hPpure (x : Fin 67) (hx : x ∈ P) : PureAt G x := by
      obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp hx
      exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
    fin_cases k
    · exact hPpure v hVP
    · exact (hRP b.first hbR).2
    · exact hPpure _ (f.path_vertex_family j 0)
    · exact hPpure _ (f.path_vertex_family j 1)
    · exact hPpure _ (f.path_vertex_family j 2)
  obtain ⟨huH,hu8,_⟩ := mem_filter.mp (mem_sdiff.mp hu).1
  have haQ : a.first ∈ Q := by
    change a.first ∈ exteriorRow u
    rw [a.isolate_row]
    exact mem_insert_self _ _
  have hbQ : a.last ∈ Q := by
    change a.last ∈ exteriorRow u
    rw [a.isolate_row]
    simp
  have hNe (k : Fin 5) (x : Fin 67) (hx : x ∈ Q) : chain k ≠ x := by
    have hxP := (mem_sdiff.mp (hQX hx)).2
    fin_cases k
    · exact fun h => hxP (h ▸ hVP)
    · exact fun h => Finset.disjoint_left.mp hDisj hx (h ▸ hbR)
    · exact fun h => hxP (h ▸ f.path_vertex_family j 0)
    · exact fun h => hxP (h ▸ f.path_vertex_family j 1)
    · exact fun h => hxP (h ▸ f.path_vertex_family j 2)
  have hCross (k : Fin 5) : ∃ l ∈ bareRow G u \ H, Bare G (chain k) l := by
    obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha huH hu8
      (mem_sdiff.mp (hQX haQ)).1 (mem_sdiff.mp (hQX hbQ)).1 (hChainH k) a.distinct
      (hNe k _ haQ) (hNe k _ hbQ) (mem_filter.mp haQ).2 (mem_filter.mp hbQ).2 (hQmiss k _ haQ) (hQmiss k _ hbQ)
    exact ⟨l,hl,hPure k l hxl⟩
  exact rank_twelve_eight_spokes_five_high_chain_impossible huH hu8 K.six_exclusive chain hChainH hChainNe hEdge hCross hChainSelected K.off

#print axioms distinct_isolate_pairs_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
