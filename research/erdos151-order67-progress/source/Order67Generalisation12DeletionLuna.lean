import Order67Generalisation12LabelledLuna
import Order67TenAnchorResidueBudget

/-! Generic edge accounting for deleting a root and a selected part of its neighborhood. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Edge deletion identity for an arbitrary deleted vertex set. -/
theorem edge_delete_balance {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (D : Finset V) :
    Q.edgeFinset.card + (Q.induce (D : Set V)).edgeFinset.card =
      (Q.induce ((univ \ D : Finset V) : Set V)).edgeFinset.card +
        ∑ x ∈ D, Q.degree x := by
  classical
  let R := univ \ D
  have hPart := Erdos151.Order67.residue_induced_edge_partition
    (G := Q) (R := univ) (T := D) (subset_univ D)
  have hUnivSet : (↑(univ : Finset V) : Set V) = Set.univ := by
    ext x
    simp
  have hUnivIso : Q.induce (↑(univ : Finset V) : Set V) ≃g Q := by
    rw [hUnivSet]
    exact Q.induceUnivIso
  have hUnivFin : (Q.induce ((univ : Finset V) : Set V)).edgeFinset.card =
      Q.edgeFinset.card := hUnivIso.card_edgeFinset_eq
  rw [hUnivFin] at hPart
  change Q.edgeFinset.card = (Q.induce (D : Set V)).edgeFinset.card +
    (Q.induce (R : Set V)).edgeFinset.card +
      ∑ x ∈ R, (D.filter (Q.Adj x)).card at hPart
  have hDis : Disjoint D R := by
    apply Finset.disjoint_left.mpr
    intro x hxD hxR
    exact (mem_sdiff.mp hxR).2 hxD
  have hUnion : D ∪ R = univ := by
    dsimp [R]
    exact union_sdiff_of_subset (subset_univ D)
  have hRow (x : V) : Q.degree x =
      (D.filter (Q.Adj x)).card + (R.filter (Q.Adj x)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    have hN : Q.neighborFinset x =
        (D.filter (Q.Adj x)) ∪ (R.filter (Q.Adj x)) := by
      ext y
      constructor
      · intro hy
        have hxy := (Q.mem_neighborFinset x y).mp hy
        by_cases hyD : y ∈ D
        · exact mem_union_left _ (mem_filter.mpr ⟨hyD, hxy⟩)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_univ _, hyD⟩, hxy⟩)
      · intro hy
        rcases mem_union.mp hy with hyD | hyR
        · exact (Q.mem_neighborFinset x y).mpr (mem_filter.mp hyD).2
        · exact (Q.mem_neighborFinset x y).mpr (mem_filter.mp hyR).2
    rw [hN, card_union_of_disjoint
      (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hDegree : (∑ x ∈ D, Q.degree x) =
      2 * (Q.induce (D : Set V)).edgeFinset.card +
        ∑ x ∈ R, (D.filter (Q.Adj x)).card := by
    calc
      _ = (∑ x ∈ D, (D.filter (Q.Adj x)).card) +
          ∑ x ∈ D, (R.filter (Q.Adj x)).card := by
        simp_rw [hRow]
        rw [sum_add_distrib]
      _ = 2 * (Q.induce (D : Set V)).edgeFinset.card +
          ∑ x ∈ R, (D.filter (Q.Adj x)).card := by
        rw [Erdos151.Order67.residue_internal_degree_sum,
          Erdos151.Order67.sum_induced_cross_contacts_comm]
  calc
    _ = (Q.induce (D : Set V)).edgeFinset.card +
        (Q.induce (R : Set V)).edgeFinset.card +
        (∑ x ∈ R, (D.filter (Q.Adj x)).card) +
        (Q.induce (D : Set V)).edgeFinset.card := by rw [hPart]
    _ = (Q.induce (R : Set V)).edgeFinset.card +
        (2 * (Q.induce (D : Set V)).edgeFinset.card +
        ∑ x ∈ R, (D.filter (Q.Adj x)).card) := by omega
    _ = (Q.induce (R : Set V)).edgeFinset.card +
        (∑ x ∈ D, Q.degree x) := by rw [← hDegree]

#print axioms edge_delete_balance

/-- Split the edges in an induced set according to whether they meet one specified vertex. -/
theorem edge_card_induce_insert {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) (T : Finset V)
    (hvT : v ∉ T) :
    (Q.induce (↑(insert v T) : Set V)).edgeFinset.card =
      (Q.induce (T : Set V)).edgeFinset.card + (T.filter (Q.Adj v)).card := by
  classical
  have hTsub : T ⊆ insert v T := subset_insert _ _
  have hPart := Erdos151.Order67.residue_induced_edge_partition
    (G := Q) (R := insert v T) (T := T) hTsub
  have hR : insert v T \ T = ({v} : Finset V) := by
    ext x
    simp [hvT]
  dsimp only at hPart
  rw [hR] at hPart
  have hSingleFin : (Q.induce (↑({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    have hV : Fintype.card {x // x ∈ (↑({v} : Finset V) : Set V)} = 1 := by simp
    have hle0 : (Q.induce (↑({v} : Finset V) : Set V)).edgeFinset.card ≤ 0 := by
      calc
        _ ≤ (Fintype.card {x // x ∈ (↑({v} : Finset V) : Set V)}).choose 2 :=
          (Q.induce (↑({v} : Finset V) : Set V)).card_edgeFinset_le_card_choose_two
        _ = 0 := by rw [hV]; decide
    exact Nat.eq_zero_of_le_zero hle0
  change (Q.induce (↑(insert v T) : Set V)).edgeFinset.card =
      (Q.induce (T : Set V)).edgeFinset.card +
        (Q.induce (↑({v} : Finset V) : Set V)).edgeFinset.card +
          ∑ x ∈ ({v} : Finset V), (T.filter (Q.Adj x)).card at hPart
  rw [hSingleFin] at hPart
  simpa using hPart

/-- Root degree splits into the retained support and marked tails inside the deleted set. -/
theorem root_degree_eq_support_add_tail
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V)
    (I T : Finset V) (hDis : Disjoint I T)
    (hI : I ⊆ Q.neighborFinset v)
    (hN : Q.neighborFinset v ⊆ I ∪ T) :
    Q.degree v = I.card + (T.filter (Q.Adj v)).card := by
  classical
  have hSplit : Q.neighborFinset v = I ∪ (Q.neighborFinset v ∩ T) := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp (hN hx) with hxI | hxT
      · exact mem_union_left _ hxI
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxT⟩)
    · intro hx
      rcases mem_union.mp hx with hxI | hxT
      · exact hI hxI
      · exact (mem_inter.mp hxT).1
  have hCard := congrArg Finset.card hSplit
  have hDis' : Disjoint I (Q.neighborFinset v ∩ T) :=
    hDis.mono subset_rfl inter_subset_right
  rw [Q.card_neighborFinset_eq_degree, card_union_of_disjoint hDis'] at hCard
  have hFilter : Q.neighborFinset v ∩ T = T.filter (Q.Adj v) := by
    ext x
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨hxN, hxT⟩
      exact ⟨hxT, (Q.mem_neighborFinset v x).mp hxN⟩
    · rintro ⟨hxT, hAdj⟩
      exact ⟨(Q.mem_neighborFinset v x).mpr hAdj, hxT⟩
  have hCross := congrArg Finset.card hFilter
  rw [hCross] at hCard
  exact hCard

#print axioms edge_card_induce_insert
#print axioms root_degree_eq_support_add_tail

/-- Delete a root together with the non-retained part of its neighborhood. The identity keeps
the root-to-tail contacts explicit, so it can be weighted separately from the internal tail
edges. -/
theorem root_deleted_edge_balance {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) (T : Finset V)
    (hvT : v ∉ T) :
    Q.edgeFinset.card + (Q.induce (T : Set V)).edgeFinset.card +
        (T.filter (Q.Adj v)).card =
      (Q.induce ((univ \ insert v T : Finset V) : Set V)).edgeFinset.card +
        Q.degree v + ∑ x ∈ T, Q.degree x := by
  classical
  have hDel := edge_delete_balance Q (insert v T)
  have hIns := edge_card_induce_insert Q v T hvT
  have hSum : (∑ x ∈ insert v T, Q.degree x) =
      Q.degree v + ∑ x ∈ T, Q.degree x := by
    rw [Finset.sum_insert hvT]
  rw [hIns, hSum] at hDel
  omega

#print axioms root_deleted_edge_balance

end Erdos151.Order67.Generalisation12.Luna
