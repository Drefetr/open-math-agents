import order67_lean.adapters.Host

/-! Boundary cases in the actual graph and finset APIs. -/

namespace Erdos151.Order67.Adapters.Tests

open scoped Classical

theorem empty_full (n : ℕ) :
    Reduction.count (predOf (∅ : Finset (Fin n))) = 0 ∧
    Reduction.count (predOf (Finset.univ : Finset (Fin n))) = n ∧
    (collect (fun _ : Fin n => False)).card = 0 ∧ (collect (fun _ : Fin n => True)).card = n := by
  rw [count_predOf, count_predOf, Finset.card_empty, Finset.card_univ, Fintype.card_fin,
    card_collect, card_collect, Reduction.count_all]
  exact ⟨rfl, rfl, Reduction.count_empty (fun _ h => h), rfl⟩

/-- A triangle on three vertices and the first two vertices of that triangle. -/
def triangle : SimpleGraph (Fin 3) := ⊤

def firstTwo : Fin 2 ↪ Fin 3 where
  toFun i := i.castSucc
  inj' := by
    intro i j h
    have e := congrArg (fun x : Fin 3 => x.val) h
    exact Fin.ext e

theorem inherited_only :
    (Residual.nonbareGraph triangle firstTwo).Adj 0 1 ∧
    ¬ (Marks (triangle.comap firstTwo)).Adj 0 1 := by
  constructor
  · rw [← inherited_eq]
    exact ⟨by change firstTwo 0 ≠ firstTwo 1; decide,
      (2 : Fin 3), by change (2 : Fin 3) ≠ firstTwo 0; decide,
      by change (2 : Fin 3) ≠ firstTwo 1; decide⟩
  · rintro ⟨_, k, h, g⟩
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases k with rfl | rfl
    · exact (triangle.comap firstTwo).irrefl h
    · exact (triangle.comap firstTwo).irrefl g

/-- The deletion is a singleton of unordered pairs, even though both orientations go away. -/
theorem delete_one {n : ℕ} (Q : SimpleGraph (Fin n)) (x y : Fin n) (e : Q.Adj x y) :
    let J := Q.deleteEdges {s(x, y)}
    J.edgeFinset.card < Q.edgeFinset.card ∧ Reduction.pairs J.Adj < Reduction.pairs Q.Adj ∧
    ¬ J.Adj y x := by
  let J := Q.deleteEdges {s(x, y)}
  have sub : J ≤ Q := Q.deleteEdges_le _
  have gone : ¬ J.Adj x y := fun h => (SimpleGraph.deleteEdges_adj.mp h).2 rfl
  have lt := (proper_iff_card sub).mp (fun rev => gone (rev e))
  exact ⟨lt, (pairs_lt_iff_card sub).mpr lt, fun h => gone h.symm⟩

theorem not_strict (Q : SimpleGraph (Fin 67)) :
    ¬ Q.edgeFinset.card < Q.edgeFinset.card :=
  fun lt => (proper_iff_card (le_refl Q)).mpr lt (le_refl Q)

end Erdos151.Order67.Adapters.Tests

/-! Independent type checks. This file is never imported by the public module. -/

namespace Erdos151.Order67.Adapters

open scoped Classical
open Erdos151.Residual Erdos151.RootedColoring

example (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ¬ ∃ S, 14 ≤ S.card ∧ SafeOn G S)
    (bad : ¬ ∃ c, GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c) :
    ∃ H : SimpleGraph (Fin 67), H.CliqueFree 4 ∧
      (∀ S, SafeOn H S → S.card ≤ 13) ∧
      (¬ ∃ c, GoodEdgeColoring (nonbareGraph H (Function.Embedding.refl _)) c) ∧
      (∀ Q : SimpleGraph (Fin 67), Witness H Q ↔ Witness G Q) ∧
      NoSigning H ∧ Diameter H ∧ (∀ v, 6 ≤ H.degree v ∧ H.degree v ≤ 13) ∧
      highCountOn G ≤ highCountOn H := by
  obtain ⟨H, r⟩ := reduce67 G h4 ((cap_iff_no_fourteen G).mpr cap) bad
  exact ⟨H, r.free, r.cap, r.bad, r.witness, r.stable, r.diameter, r.degree, r.highCount_le⟩

example {n : ℕ} (G Q : SimpleGraph (Fin n)) :
    Witness G Q ↔ Q ≤ nonbareGraph G (Function.Embedding.refl _) ∧
      (¬ ∃ c, GoodEdgeColoring Q c) ∧
      ∀ J : SimpleGraph (Fin n), J ≤ Q → J.edgeFinset.card < Q.edgeFinset.card →
        ∃ c, GoodEdgeColoring J c := Iff.rfl

example (G H : SimpleGraph (Fin 67)) (r : Reduced G H) :
    (∀ v, bareDegree G v ≤ bareDegree H v) ∧
    (∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree H v) ∧
    (∀ T, SafeOn H T → SafeOn G T) ∧ Marks H ≤ Marks G ∧
    Reduction.active (ofSimple H) = Reduction.active (ofSimple G) ∧
    ∃ Q, Witness H Q ∧ Witness G Q := by
  obtain ⟨Q, w⟩ := (noncolourable_iff_witness H).mp r.bad
  exact ⟨r.bareDegree_le, r.high, r.safe, r.marks_le, r.accounting.2.1, Q, w, (r.witness Q).mp w⟩

#check reduce67
#check Reduced.accounting
#check comparison
#check inherited_eq
#check witness_iff
#print axioms ofSimple
#print axioms toSimple
#print axioms ofSimple_adj
#print axioms toSimple_adj
#print axioms toSimple_ofSimple
#print axioms ofSimple_toSimple
#print axioms sub_iff
#print axioms le_iff
#print axioms mem_collect
#print axioms predOf_collect
#print axioms collect_predOf
#print axioms count_eq_card
#print axioms count_predOf
#print axioms card_collect
#print axioms degree_eq
#print axioms proper_iff_card
#print axioms pairs_lt_iff_card
#print axioms bare_iff
#print axioms bareDegree_eq
#print axioms high_iff
#print axioms highCount_eq
#print axioms safe_iff
#print axioms safe_collect_iff
#print axioms cap_iff
#print axioms cap_iff_no_fourteen
#print axioms k4free_iff
#print axioms complete_iff
#print axioms noSigning_iff
#print axioms ambientBare_iff
#print axioms safe_iff_ambientSafe
#print axioms good_iff
#print axioms colourable_iff
#print axioms inherited_eq
#print axioms marked_eq
#print axioms marked_colourable_iff
#print axioms minimal_iff
#print axioms witness_iff
#print axioms noncolourable_iff_witness
#print axioms comparison
#print axioms degree_split
#print axioms reduce67
#print axioms Reduced.accounting
#print axioms Tests.empty_full
#print axioms Tests.inherited_only
#print axioms Tests.delete_one
#print axioms Tests.not_strict

end Erdos151.Order67.Adapters
