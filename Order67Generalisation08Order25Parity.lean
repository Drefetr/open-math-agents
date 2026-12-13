import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic
import Order67Reduction

/-!
G08 §3: abstract order-25 parity reduction.  The order-24 minimum-degree
statement is deliberately a hypothesis; finite coverage is a separate premise.
-/

namespace Erdos151.Generalisation08

open Finset SimpleGraph

def IndependentSet {W : Type} (G : SimpleGraph W) (I : Finset W) : Prop :=
  G.IsIndepSet (↑I : Set W)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A set is safe when it is triangle-free and every one of its edges has an
ambient common-neighbour witness. -/
def SafeSet {W : Type} (G : SimpleGraph W) (S : Finset W) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
  (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z)

/-- The order-24 hand/computational input in a form that can be applied after
induced restriction. -/
def Order24Base : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    Fintype.card W = 24 →
    (∀ I : Finset W, IndependentSet F I → I.card ≤ 6) →
    (∀ S : Finset W, SafeSet F S → S.card ≤ 7) →
    ∀ w : W, 6 ≤ F.degree w

/-- Delete one vertex, keeping the remaining vertices as a subtype. -/
def deleteVertex (G : SimpleGraph V) (x : V) : SimpleGraph {y : V // y ≠ x} :=
  G.induce {z | z ≠ x}

/-- In a K4-free graph every open neighbourhood is safe. -/
theorem neighborhood_safe_of_four_free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (v : V) : SafeSet G (G.neighborFinset v) := by
  classical
  constructor
  · intro a ha b hb c hc hTri
    have hTriangle : G.IsNClique 3 ({a, b, c} : Finset V) :=
      G.is3Clique_triple_iff.mpr hTri
    have hV : ∀ z ∈ ({a, b, c} : Finset V), G.Adj v z := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with hza | hzb | hzc
      · simpa [hza] using (G.mem_neighborFinset v a).mp ha
      · simpa [hzb] using (G.mem_neighborFinset v b).mp hb
      · simpa [hzc] using (G.mem_neighborFinset v c).mp hc
    exact hG _ (hTriangle.insert hV)
  · intro a ha b hb _
    refine ⟨v, ?_, ?_⟩
    · exact (G.mem_neighborFinset v a).mp ha |>.symm
    · exact (G.mem_neighborFinset v b).mp hb |>.symm

/-- The local safe-set encoding agrees with the project's ambient-bare-edge
definition on every fixed finite order. -/
theorem safeSet_iff_project_safe {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    SafeSet G S ↔ Erdos151.Order67.Safe G S := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro a ha b hb hbare
    obtain ⟨z, haz, hbz⟩ := h.2 a ha b hb hbare.1
    exact hbare.2 ⟨z, haz.symm, hbz.symm⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro a ha b hb hAdj
    have hNoBare : ¬ Erdos151.Order67.Bare G a b := h.2 a ha b hb
    by_cases hWitness : ∃ z, G.Adj a z ∧ G.Adj b z
    · exact hWitness
    · have hNoCommon : ¬ ∃ w, G.Adj w a ∧ G.Adj w b := by
        intro hw
        rcases hw with ⟨w, hwa, hwb⟩
        exact hWitness ⟨w, hwa.symm, hwb.symm⟩
      exact False.elim (hNoBare ⟨hAdj, hNoCommon⟩)

/-- The pointwise independent-set encoding agrees with the project's
`SimpleGraph.IsIndepSet` on finitary graphs. -/
theorem independentSet_iff_project_indep {n : ℕ} (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) :
    IndependentSet G I ↔ G.IsIndepSet (↑I : Set (Fin n)) := by
  rfl

/-- A vertex deletion cannot increase the degree of a surviving vertex. -/
theorem deleted_degree_le (G : SimpleGraph V) (x y : V) (hy : y ≠ x)
    [DecidableRel G.Adj] [DecidableRel (deleteVertex G x).Adj] :
    (deleteVertex G x).degree ⟨y, hy⟩ ≤ G.degree y := by
  classical
  let F := deleteVertex G x
  let N := F.neighborFinset ⟨y, hy⟩
  let M := N.image Subtype.val
  have hImageCard : M.card = N.card :=
    Finset.card_image_of_injective N Subtype.val_injective
  have hSub : M ⊆ G.neighborFinset y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    have hw' : F.Adj ⟨y, hy⟩ w := (F.mem_neighborFinset _ _).mp hw
    exact (G.mem_neighborFinset _ _).mpr (by simpa [F, deleteVertex] using hw')
  have hCard := Finset.card_le_card hSub
  rw [hImageCard, G.card_neighborFinset_eq_degree] at hCard
  rw [F.card_neighborFinset_eq_degree] at hCard
  simpa [N, F, deleteVertex, SimpleGraph.card_neighborFinset_eq_degree] using hCard

/-- If the deleted vertex is adjacent to the surviving vertex, its degree drops
by at least one (the exact identity is unnecessary for the parity argument). -/
theorem deleted_degree_plus_one_le (G : SimpleGraph V) (x y : V) (hy : y ≠ x)
    (hAdj : G.Adj y x) [DecidableRel G.Adj] [DecidableRel (deleteVertex G x).Adj] :
    (deleteVertex G x).degree ⟨y, hy⟩ + 1 ≤ G.degree y := by
  classical
  let F := deleteVertex G x
  let N := F.neighborFinset ⟨y, hy⟩
  let M := N.image Subtype.val
  have hImageCard : M.card = N.card :=
    Finset.card_image_of_injective N Subtype.val_injective
  have hSub : insert x M ⊆ G.neighborFinset y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).mpr hAdj
    · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      have hw' : F.Adj ⟨y, hy⟩ w := (F.mem_neighborFinset _ _).mp hw
      exact (G.mem_neighborFinset _ _).mpr (by simpa [F, deleteVertex] using hw')
  have hxNot : x ∉ M := by
    intro hx
    rcases Finset.mem_image.mp hx with ⟨w, hw, hwx⟩
    exact w.property hwx
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hxNot, hImageCard,
    G.card_neighborFinset_eq_degree] at hCard
  rw [F.card_neighborFinset_eq_degree] at hCard
  simpa [N, F, deleteVertex, SimpleGraph.card_neighborFinset_eq_degree] using hCard

/-- A hypothetical order-25 graph inherits both extremal restrictions on every
induced vertex deletion.  The neighborhood-safe premise is the standard
K4-free consequence and is exposed for easy reuse by a caller. -/
theorem order25_impossible_of_order24_base
    (hBase : Order24Base)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hCard : Fintype.card V = 25)
    [∀ x, DecidableRel (deleteVertex G x).Adj]
    (hIndep : ∀ I : Finset V, IndependentSet G I → I.card ≤ 6)
    (hSafe : ∀ S : Finset V, SafeSet G S → S.card ≤ 7)
    (hNeighborhoodSafe : ∀ v : V, SafeSet G (G.neighborFinset v)) : False := by
  classical
  have hCardDel (x : V) : Fintype.card {y : V // y ≠ x} = 24 := by
    simp [hCard]
  have hIndDel (x : V) :
      ∀ I : Finset {y : V // y ≠ x}, IndependentSet (deleteVertex G x) I → I.card ≤ 6 := by
    intro I hI
    let J := I.image Subtype.val
    have hJ : IndependentSet G J := by
      change G.IsIndepSet (↑J : Set V)
      rw [SimpleGraph.isIndepSet_iff]
      change (deleteVertex G x).IsIndepSet (↑I : Set {y : V // y ≠ x}) at hI
      rw [SimpleGraph.isIndepSet_iff] at hI
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      have hne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
      have hnot := ((deleteVertex G x).isIndepSet_iff.mp hI) ha' hb' hne
      intro hAdj
      exact hnot (by simpa [deleteVertex] using hAdj)
    have hCardJ : J.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
    rw [← hCardJ]
    exact hIndep J hJ
  have hSafeDel (x : V) :
      ∀ S : Finset {y : V // y ≠ x}, SafeSet (deleteVertex G x) S → S.card ≤ 7 := by
    intro S hS
    let J := S.image Subtype.val
    have hJ : SafeSet G J := by
      constructor
      · intro a ha b hb c hc hTri
        rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
        have hTri' : (deleteVertex G x).Adj a' b' ∧
            (deleteVertex G x).Adj a' c' ∧ (deleteVertex G x).Adj b' c' := by
          simpa [deleteVertex] using hTri
        exact hS.1 a' ha' b' hb' c' hc' hTri'
      · intro a ha b hb hAdj
        rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        have hAdj' : (deleteVertex G x).Adj a' b' := by
          simpa [deleteVertex] using hAdj
        obtain ⟨z, haz, hbz⟩ := hS.2 a' ha' b' hb' hAdj'
        exact ⟨z.val, by simpa [deleteVertex] using haz,
          by simpa [deleteVertex] using hbz⟩
    have hCardJ : J.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    rw [← hCardJ]
    exact hSafe J hJ
  have hMinDel (x : V) : ∀ y : {z : V // z ≠ x},
      6 ≤ (deleteVertex G x).degree y := by
    intro y
    exact hBase (W := {z : V // z ≠ x}) (deleteVertex G x) (hCardDel x)
      (hIndDel x) (hSafeDel x) y
  have hMin (v : V) : 6 ≤ G.degree v := by
    obtain ⟨x, hx⟩ : ∃ x : V, x ≠ v := by
      by_contra h
      have hall : ∀ x : V, x = v := by
        intro x
        by_contra hne
        exact h ⟨x, hne⟩
      have hcardle : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr (by
          intro a b
          rw [hall a, hall b])
      omega
    have hdel := hMinDel x ⟨v, hx.symm⟩
    exact hdel.trans (deleted_degree_le G x v hx.symm)
  have hPos (v : V) : (G.neighborFinset v).Nonempty := by
    have hCardN := G.card_neighborFinset_eq_degree v
    have hmin := hMin v
    have hp : 0 < (G.neighborFinset v).card := by rw [hCardN]; omega
    exact Finset.card_pos.mp hp
  have hSeven (v : V) : 7 ≤ G.degree v := by
    obtain ⟨x, hx⟩ := hPos v
    have hAdj : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hdeg := hMinDel x ⟨v, hAdj.ne⟩
    have hplus := deleted_degree_plus_one_le G x v hAdj.ne hAdj
    calc
      7 ≤ (deleteVertex G x).degree ⟨v, hAdj.ne⟩ + 1 := by omega
      _ ≤ G.degree v := hplus
  have hMax (v : V) : G.degree v ≤ 7 := by
    have hN := hSafe (G.neighborFinset v) (hNeighborhoodSafe v)
    rw [G.card_neighborFinset_eq_degree] at hN
    exact hN
  have hReg (v : V) : G.degree v = 7 := by
    have hL := hSeven v
    have hU := hMax v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsum7 : (∑ v : V, G.degree v) = 7 * Fintype.card V := by
    calc
      (∑ v : V, G.degree v) = ∑ _v : V, 7 :=
        Finset.sum_congr rfl (fun v _ => hReg v)
      _ = 7 * Fintype.card V := by simp; ring
  rw [hsum7, hCard] at hsum
  omega

/-- The order-25 conclusion stated entirely in the project's actual finite-graph
language. Its sole lower-order premise is the order-24 minimum-degree theorem. -/
theorem order25_impossible_of_project_profile
    (hBase : Order24Base)
    (G : SimpleGraph (Fin 25)) (hG : G.CliqueFree 4)
    (hIndep : ∀ I : Finset (Fin 25), G.IsIndepSet (↑I : Set (Fin 25)) → I.card ≤ 6)
    (hSafe : ∀ S : Finset (Fin 25), Erdos151.Order67.Safe G S → S.card ≤ 7) : False := by
  classical
  apply order25_impossible_of_order24_base hBase G (by simp)
  · intro I hI
    exact hIndep I ((independentSet_iff_project_indep G I).mp hI)
  · intro S hS
    exact hSafe S (safeSet_iff_project_safe G S |>.mp hS)
  · intro v
    exact neighborhood_safe_of_four_free G hG v

end Erdos151.Generalisation08

#print axioms Erdos151.Generalisation08.deleted_degree_le
#print axioms Erdos151.Generalisation08.deleted_degree_plus_one_le
#print axioms Erdos151.Generalisation08.order25_impossible_of_order24_base
#print axioms Erdos151.Generalisation08.neighborhood_safe_of_four_free
#print axioms Erdos151.Generalisation08.safeSet_iff_project_safe
#print axioms Erdos151.Generalisation08.independentSet_iff_project_indep
#print axioms Erdos151.Generalisation08.order25_impossible_of_project_profile
