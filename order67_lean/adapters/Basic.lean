import Mathlib.Combinatorics.SimpleGraph.Finite
import order67_lean.reduction.Presentation

/-! The graph and counting interface. No historical Erdős modules are needed. -/

namespace Erdos151.Order67.Adapters

open scoped Classical
variable {V : Type} {n : ℕ}

def ofSimple (G : SimpleGraph V) : Reduction.Graph V where
  adj := G.Adj
  symm := fun h => h.symm
  loopless := fun _ h => G.irrefl h

def toSimple (G : Reduction.Graph V) : SimpleGraph V where
  Adj := G.adj
  symm.symm := fun _ _ h => G.symm h
  loopless.irrefl := G.loopless

@[simp] theorem ofSimple_adj (G : SimpleGraph V) (x y : V) :
    (ofSimple G).adj x y ↔ G.Adj x y := Iff.rfl

@[simp] theorem toSimple_adj (G : Reduction.Graph V) (x y : V) :
    (toSimple G).Adj x y ↔ G.adj x y := Iff.rfl

@[simp] theorem toSimple_ofSimple (G : SimpleGraph V) : toSimple (ofSimple G) = G :=
  SimpleGraph.ext rfl

@[simp] theorem ofSimple_toSimple (G : Reduction.Graph V) : ofSimple (toSimple G) = G :=
  Reduction.Graph.ext (fun _ _ e => e) (fun _ _ e => e)

theorem sub_iff {G H : SimpleGraph V} : Reduction.Sub (ofSimple G) (ofSimple H) ↔ G ≤ H :=
  Iff.rfl

theorem le_iff {G H : Reduction.Graph V} : toSimple G ≤ toSimple H ↔ Reduction.Sub G H :=
  Iff.rfl

def predOf (T : Finset (Fin n)) (i : Fin n) : Prop := i ∈ T

noncomputable def collect (S : Fin n → Prop) : Finset (Fin n) := Finset.univ.filter S

@[simp] theorem mem_collect {S : Fin n → Prop} {i : Fin n} : i ∈ collect S ↔ S i :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

@[simp] theorem predOf_collect (S : Fin n → Prop) : predOf (collect S) = S :=
  funext fun _ => propext mem_collect

@[simp] theorem collect_predOf (T : Finset (Fin n)) : collect (predOf T) = T :=
  Finset.ext fun _ => mem_collect

theorem count_eq_card {S : Fin n → Prop} (T : Finset (Fin n))
    (spec : ∀ i, i ∈ T ↔ S i) : Reduction.count S = T.card :=
  (Reduction.count_eq_length T.toList T.nodup_toList
    (fun i => Finset.mem_toList.trans (spec i))).trans T.length_toList

theorem count_predOf (T : Finset (Fin n)) : Reduction.count (predOf T) = T.card :=
  count_eq_card T (fun _ => Iff.rfl)

theorem card_collect (S : Fin n → Prop) : (collect S).card = Reduction.count S :=
  (count_eq_card _ (fun _ => mem_collect)).symm

theorem degree_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Reduction.degree (ofSimple G) v = G.degree v :=
  (count_eq_card (G.neighborFinset v) (G.mem_neighborFinset v)).trans
    (G.card_neighborFinset_eq_degree v)

/-- Strict comparison uses inclusion. A smaller cardinality alone cannot imply inclusion. -/
theorem proper_iff_card {J Q : SimpleGraph (Fin n)} [DecidableRel J.Adj] [DecidableRel Q.Adj]
    (le : J ≤ Q) : ¬ Q ≤ J ↔ J.edgeFinset.card < Q.edgeFinset.card :=
  ⟨fun p => Finset.card_lt_card
      (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr (lt_of_le_not_ge le p)),
    fun lt rev => Nat.not_le_of_lt lt
      (Finset.card_le_card (SimpleGraph.edgeFinset_subset_edgeFinset.mpr rev))⟩

/-- The left side counts ordered pairs, the right side unordered edges. -/
theorem pairs_lt_iff_card {J Q : SimpleGraph (Fin n)} [DecidableRel J.Adj] [DecidableRel Q.Adj]
    (le : J ≤ Q) :
    Reduction.pairs J.Adj < Reduction.pairs Q.Adj ↔ J.edgeFinset.card < Q.edgeFinset.card :=
  (Reduction.Sub.proper_iff (sub_iff.mpr le)).symm.trans (proper_iff_card le)

end Erdos151.Order67.Adapters
