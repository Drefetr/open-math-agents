import Order67Generalisation12RootDeletionLuna

/-! Count the original high root and all its high forbidden neighbours among the actual deletions. -/
namespace Erdos151.Order67.Generalisation12.Luna
open Finset SimpleGraph
open scoped Classical

theorem highCount_induce_plus_removed {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.forbidden.Adj] (R D : Finset V)
    (hd : D ⊆ highVertices L) (hR : Disjoint R D) :
    highCount (induceLabelled L R)+D.card≤highCount L := by
  classical
  let e : {x // x∈R} ↪ V := Function.Embedding.subtype _
  let C := (highVertices (induceLabelled L R)).map e
  have hc : C⊆highVertices L ∩ R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans (forbidden_degree_le_of_induce L R x)⟩,x.property⟩
  have hj := card_le_card (union_subset (hc.trans inter_subset_left) hd)
  rw [card_union_of_disjoint (hR.mono_left (hc.trans inter_subset_right))] at hj
  simpa only [C,card_map,highCount] using hj

theorem root_deletion_high_budget {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V)
    (hm : ∀ x∈I, (markedGraph L).Adj v x) :
    highCount (induceLabelled L (rootDeletionVertices L.graph v I))+
      ((highVertices L).filter (L.forbidden.Adj v)).card+
      (if 6≤L.forbidden.degree v then 1 else 0) ≤ highCount L := by
  classical
  let R := rootDeletionVertices L.graph v I
  let H := highVertices L
  let T := H.filter (L.forbidden.Adj v)
  have hT : T⊆H := filter_subset _ _
  have rootOut : v∉R := by
    intro h
    rcases mem_union.mp h with h|h
    · exact L.graph.irrefl (hm v h).1
    · exact L.graphᶜ.irrefl ((L.graphᶜ.mem_neighborFinset _ _).mp h)
  have hRT : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    have hf := (mem_filter.mp ht).2
    rcases mem_union.mp hz with h|h
    · exact (hm z h).2 hf
    · exact ((L.graph.compl_adj _ _).mp ((L.graphᶜ.mem_neighborFinset _ _).mp h)).2 (L.forbidden_subgraph hf)
  by_cases h : 6≤L.forbidden.degree v
  · have hv : v∈H := mem_filter.mpr ⟨mem_univ _,h⟩
    have hvt : v∉T := fun hz => L.forbidden.irrefl (mem_filter.mp hz).2
    have hD : Disjoint R (insert v T) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      rcases mem_insert.mp hz' with rfl|h'
      · exact rootOut hz
      · exact Finset.disjoint_left.mp hRT hz h'
    have u := highCount_induce_plus_removed L R (insert v T) (insert_subset hv hT) hD
    rw [card_insert_of_notMem hvt] at u
    rw [if_pos h]
    change highCount (induceLabelled L R)+T.card+1≤highCount L
    omega
  · rw [if_neg h,add_zero]
    exact highCount_induce_plus_removed L R T hT hRT

theorem root_deletion_order {V : Type*} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] (v : V) (I : Finset V) (hi : I⊆L.graph.neighborFinset v) :
    (rootDeletionVertices L.graph v I).card = Fintype.card V-1-L.graph.degree v+I.card := by
  classical
  have dis : Disjoint I (L.graphᶜ.neighborFinset v) := by
    refine Finset.disjoint_left.mpr (fun x hx hc => ?_)
    exact ((L.graph.compl_adj _ _).mp ((L.graphᶜ.mem_neighborFinset _ _).mp hc)).2 ((L.graph.mem_neighborFinset _ _).mp (hi hx))
  rw [rootDeletionVertices,card_union_of_disjoint dis,L.graphᶜ.card_neighborFinset_eq_degree,L.graph.degree_compl]
  omega

#print axioms highCount_induce_plus_removed
#print axioms root_deletion_high_budget
#print axioms root_deletion_order
end Erdos151.Order67.Generalisation12.Luna