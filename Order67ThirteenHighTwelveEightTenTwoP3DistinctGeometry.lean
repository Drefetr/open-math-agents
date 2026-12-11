import Order67ThirteenHighTwelveEightTenTwoP3PairMates
import Order67ThirteenHighTwelveEightTenIsolateResidualLink

/-! Disjoint isolate pairs attach to different paths and share a pure exterior cut. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

theorem distinct_probe_geometry (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {u v : Fin 67} (hu : u ∈ f.isolateSet) (hv : v ∈ f.isolateSet)
    (huv : u ≠ v) (hA : f.isolateSet = {u,v}) (K : IsolateProbe f u) (L : IsolateProbe f v)
    (hDisj : Disjoint (exteriorRow (G := G) (H := H) u) (exteriorRow (G := G) (H := H) v)) :
    ∃ i j : Fin 2, Nonempty (AssignedPath f u i) ∧ Nonempty (AssignedPath f v j) ∧
      i ≠ j ∧ v ∈ K.anchors ∧ K.anchors ∩ f.pathSet j = f.leaves j := by
  classical
  have hCap := f.exterior_family_cap t ctx hH hAlpha h8
  have hA' : f.isolateSet = {v,u} := hA.trans (pair_comm _ _)
  obtain ⟨hvK,i,hi,hKOther⟩ := (f.isolate_family_support ctx hH hAlpha hu hv huv hA K.indep K.omits K.four K.row K.columns).2 hDisj
  obtain ⟨_,j,hj,_⟩ := (f.isolate_family_support ctx hH hAlpha hv hu huv.symm hA' L.indep L.omits L.four L.row L.columns).2 hDisj.symm
  have hIJ : i ≠ j := by
    intro he
    subst j
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (exteriorRow (G := G) (H := H) (f.path i 0)).card by
      rw [f.leaf_exterior_card i (a := 0) (by decide)]; decide)
    exact Finset.disjoint_left.mp hDisj (K.middle_choice_assigns_endpoints i hi 0 (by decide) ha)
      (L.middle_choice_assigns_endpoints i hj 0 (by decide) ha)
  exact ⟨i,j,K.middle_choice_assigns_pair hu hCap i hi,L.middle_choice_assigns_pair hv hCap j hj,
    hIJ,hvK,hKOther j hIJ.symm⟩

theorem AssignedPath.each_mate_two {u : Fin 67} {i : Fin 2} (p : AssignedPath f u i) (hu : u ∈ f.isolateSet) :
    ∀ x ∈ exteriorRow (G := G) (H := H) u, 2 ≤ bareContacts G (eightTenHighs G H) x := by
  classical
  intro x hx
  have hux := (mem_filter.mp hx).2
  have hFromEndpoint (a : Fin 3) (hax : Bare G (f.path i a) x) : 2 ≤ bareContacts G (eightTenHighs G H) x := by
    have hSub : ({u,f.path i a} : Finset (Fin 67)) ⊆ (eightTenHighs G H).filter (Bare G x) :=
      insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,flipBare hux⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨f.path_vertex_family i a,flipBare hax⟩))
    have hn : u ∉ ({f.path i a} : Finset (Fin 67)) := fun h =>
      Finset.disjoint_left.mp (f.path_disjoint_isolates i) (mem_map.mpr ⟨a,mem_univ _,(mem_singleton.mp h).symm⟩) hu
    have hc := card_le_card hSub
    rwa [card_insert_of_notMem hn,card_singleton] at hc
  rw [p.isolate_row,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · apply hFromEndpoint 0
    have h : p.first ∈ exteriorRow (G := G) (H := H) (f.path i 0) := by rw [p.first_row]; exact mem_singleton_self _
    exact (mem_filter.mp h).2
  · apply hFromEndpoint 2
    have h : p.last ∈ exteriorRow (G := G) (H := H) (f.path i 2) := by rw [p.last_row]; exact mem_singleton_self _
    exact (mem_filter.mp h).2

#print axioms distinct_probe_geometry
#print axioms AssignedPath.each_mate_two

theorem AssignedPath.path_exterior_sub {u : Fin 67} {i : Fin 2} (p : AssignedPath f u i) (a : Fin 3) :
    exteriorRow (G := G) (H := H) (f.path i a) ⊆ exteriorRow (G := G) (H := H) u := by
  classical
  intro x hx
  fin_cases a
  · change x ∈ exteriorRow (G := G) (H := H) (f.path i 0) at hx
    rw [p.first_row,mem_singleton] at hx
    simpa only [p.isolate_row,hx] using (show p.first ∈ ({p.first,p.last} : Finset (Fin 67)) from mem_insert_self _ _)
  · exact (f.middle_has_no_exterior i (mem_filter.mp hx).1 (mem_filter.mp hx).2).elim
  · change x ∈ exteriorRow (G := G) (H := H) (f.path i 2) at hx
    rw [p.last_row,mem_singleton] at hx
    simpa only [p.isolate_row,hx] using (show p.last ∈ ({p.first,p.last} : Finset (Fin 67)) from mem_insert_of_mem (mem_singleton_self _))

theorem disjoint_pairs_residual_misses {u v : Fin 67} {i j : Fin 2}
    (a : AssignedPath f u i) (b : AssignedPath f v j) (hIJ : i ≠ j) (hA : f.isolateSet = {u,v})
    {z : Fin 67} (hz : z ∈ (H \ eightTenHighs G H) \ (exteriorRow (G := G) (H := H) u ∪ exteriorRow (G := G) (H := H) v)) :
    ∀ x ∈ eightTenHighs G H, ¬ Bare G z x := by
  classical
  obtain ⟨hzH,hzNot⟩ := mem_sdiff.mp hz
  intro x hx hzx
  have hzRow : z ∈ exteriorRow (G := G) (H := H) x := mem_filter.mpr ⟨hzH,flipBare hzx⟩
  by_cases hxPath : x ∈ f.pathSet 0 ∪ f.pathSet 1
  · have hPath (k : Fin 2) (hxk : x ∈ f.pathSet k) : False := by
      obtain ⟨l,_,rfl⟩ := mem_map.mp hxk
      have hk : k = i ∨ k = j := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      rcases hk with rfl | rfl
      · exact hzNot (mem_union_left _ (a.path_exterior_sub l hzRow))
      · exact hzNot (mem_union_right _ (b.path_exterior_sub l hzRow))
    exact (mem_union.mp hxPath).elim (hPath 0) (hPath 1)
  · have hxIso : x ∈ f.isolateSet := mem_sdiff.mpr ⟨hx,hxPath⟩
    rw [hA,mem_insert,mem_singleton] at hxIso
    rcases hxIso with rfl | rfl
    · exact hzNot (mem_union_left _ hzRow)
    · exact hzNot (mem_union_right _ hzRow)

end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
