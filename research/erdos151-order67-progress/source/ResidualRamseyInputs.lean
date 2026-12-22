import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

open Finset
open scoped BigOperators

namespace Erdos151.Residual

/-- The triangle-free formulation of `R(3, 8) ≤ r`. -/
def RamseyEightOn (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin r), G.CliqueFree 3 →
    ∃ I : Finset (Fin r), 8 ≤ I.card ∧ G.IsIndepSet (I : Set (Fin r))

/-- Edge lower bound for triangle-free graphs with no independent nine-set. -/
def RamseyDensityAt (n minimumEdges : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ 8) →
    minimumEdges ≤ G.edgeFinset.card

private theorem independent_map_comap {V W : Type*} (G : SimpleGraph W) (f : V ↪ W)
    (I : Finset V) (hI : (G.comap f).IsIndepSet (I : Set V)) :
    G.IsIndepSet (I.map f : Set W) := by
  rw [SimpleGraph.isIndepSet_iff] at hI ⊢
  intro a ha b hb hne
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  exact hI hx hy (fun h => hne (congrArg f h))

/-- A vertex with enough nonneighbors extends an independent eight-set
supplied by the Ramsey premise. -/
theorem independent_nine_of_nonneighbors {n r : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (root : Fin n) (hsize : G.degree root + r + 1 ≤ n)
    (hG : G.CliqueFree 3) (hRamsey : RamseyEightOn r) :
    ∃ I : Finset (Fin n), 9 ≤ I.card ∧ G.IsIndepSet (I : Set (Fin n)) := by
  let excluded := insert root (G.neighborFinset root)
  let remaining := (univ : Finset (Fin n)) \ excluded
  have hexcluded : excluded.card = G.degree root + 1 := by
    simp [excluded, card_insert_of_notMem, G.card_neighborFinset_eq_degree]
  have hremaining : remaining.card + excluded.card = n := by
    simpa [remaining] using card_sdiff_add_card_eq_card (subset_univ excluded)
  obtain ⟨chosen, hchosen, hcard⟩ := exists_subset_card_eq
    (show r ≤ remaining.card by omega)
  let index : chosen ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using hcard)
  let f : Fin r ↪ Fin n := index.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hlink : (G.comap f).CliqueFree 3 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  obtain ⟨I, hIcard, hI⟩ := hRamsey (G.comap f) hlink
  let J := I.map f
  have hJ : G.IsIndepSet (J : Set (Fin n)) := independent_map_comap G f I hI
  have hout (x : Fin n) (hx : x ∈ J) : x ≠ root ∧ ¬ G.Adj root x := by
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    have hmem : f y ∈ remaining := hchosen (index.symm y).property
    simpa [remaining, excluded, G.mem_neighborFinset] using hmem
  refine ⟨insert root J, ?_, ?_⟩
  · have hnot : root ∉ J := fun h => (hout root h).1 rfl
    rw [card_insert_of_notMem hnot, card_map]
    omega
  · rw [SimpleGraph.isIndepSet_iff] at hJ ⊢
    intro a ha b hb hne
    rcases mem_insert.mp ha with haRoot | haJ
    · subst a
      rcases mem_insert.mp hb with hbRoot | hbJ
      · exact (hne hbRoot.symm).elim
      · exact (hout b hbJ).2
    · rcases mem_insert.mp hb with hbRoot | hbJ
      · subst b
        exact fun h => (hout a haJ).2 h.symm
      · exact hJ haJ hbJ hne

/-- Without an independent nine-set, each vertex has fewer nonneighbors than
the order in the Ramsey premise. -/
theorem degree_lower_of_no_independent_nine {n r : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (root : Fin n) (hG : G.CliqueFree 3) (hRamsey : RamseyEightOn r)
    (hind : ∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) → I.card ≤ 8) :
    n ≤ G.degree root + r := by
  by_contra! hn
  obtain ⟨I, hi, hI⟩ := independent_nine_of_nonneighbors G root (by omega) hG hRamsey
  have hsmall := hind I hI
  omega

/-- Averaging the 34 vertex-deleted subgraphs reduces the order-34 input to
the order-33 density statement. -/
theorem density34_of_density33 (h33 : RamseyDensityAt 33 118) : RamseyDensityAt 34 126 := by
  intro G inst hG hind
  classical
  have hdelete (x : Fin 34) : 118 + G.degree x ≤ G.edgeFinset.card := by
    let S := (univ : Finset (Fin 34)).erase x
    have hS : S.card = 33 := by simp [S, card_erase_of_mem]
    let reindex : Fin 33 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    let f : Fin 33 ↪ Fin 34 := reindex.toEmbedding.trans (Function.Embedding.subtype _)
    let K := G.comap f
    have hK : K.CliqueFree 3 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
    have hcount := h33 K hK (fun I hI => by
      simpa using hind (I.map f) (independent_map_comap G f I hI))
    let relabel : K ≃g G.induce (S : Set (Fin 34)) :=
      SimpleGraph.Iso.comap reindex (G.induce (S : Set (Fin 34)))
    rw [relabel.card_edgeFinset_eq] at hcount
    have hSset : (S : Set (Fin 34)) = {x}ᶜ := by ext y; simp [S]
    let toComplement : G.induce (S : Set (Fin 34)) ≃g G.induce {x}ᶜ :=
      { toEquiv := Equiv.setCongr hSset, map_rel_iff' := Iff.rfl }
    rw [toComplement.card_edgeFinset_eq, G.card_edgeFinset_induce_compl_singleton,
      G.card_edgeFinset_deleteIncidenceSet] at hcount
    omega
  have hsum : (∑ x : Fin 34, (118 + G.degree x)) ≤ ∑ _x : Fin 34, G.edgeFinset.card :=
    Finset.sum_le_sum (fun x _ => hdelete x)
  rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

end Erdos151.Residual
