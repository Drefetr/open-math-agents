import order67_lean.adapters.Graph
import ResidualComparison
import order67_lean.reduction.Invariants

/-! Ambient restrictions, colourings and spanning minimal witnesses. -/

namespace Erdos151.Order67.Adapters

open scoped Classical
open Erdos151.Residual Erdos151.RootedColoring

variable {V W : Type} {n : ℕ}

abbrev Marks (G : SimpleGraph V) := nonbareGraph G (Function.Embedding.refl V)

def Colourable (Q : SimpleGraph V) : Prop := ∃ c, GoodEdgeColoring Q c

/-- Minimality is intrinsic to Q and concerns all proper spanning subgraphs. -/
def Minimal (Q : SimpleGraph (Fin n)) : Prop :=
  ¬ Colourable Q ∧ ∀ J : SimpleGraph (Fin n), J ≤ Q →
    J.edgeFinset.card < Q.edgeFinset.card → Colourable J

def Witness (G Q : SimpleGraph (Fin n)) : Prop := Q ≤ Marks G ∧ Minimal Q

theorem ambientBare_iff (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Bare G i j ↔ ambientBare G i j :=
  and_congr_right fun _ => not_congr (Reduction.common_iff (G := ofSimple G))

/-- Full-host consumer for the two comparison graphs in ResidualComparison. -/
theorem safe_iff_ambientSafe (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SafeOn G S ↔ AmbientSafe G (Function.Embedding.refl _) S := by
  rw [← safe_iff]
  constructor
  · intro h
    exact ⟨fun x y hx hy e => h.2 x hx y hy ((ambientBare_iff G x y).mpr e),
      fun x y z hx hy hz xy yz zx => h.1 x hx y hy z hz ⟨xy, yz, zx⟩⟩
  · intro h
    exact ⟨fun _ hx _ hy _ hz t => h.2 hx hy hz t.1 t.2.1 t.2.2,
      fun x hx y hy e => h.1 hx hy ((ambientBare_iff G x y).mp e)⟩

theorem good_iff (Q : SimpleGraph V) (c : V → V → Bool) :
    Reduction.Good (ofSimple Q) c ↔ GoodEdgeColoring Q c := Iff.rfl

theorem colourable_iff (Q : SimpleGraph V) :
    Reduction.Colourable (ofSimple Q) ↔ Colourable Q := Iff.rfl

/-- Take the marks first. The common neighbour ranges over the entire ambient type. -/
theorem inherited_eq (G : SimpleGraph V) (f : W ↪ V) :
    toSimple (Reduction.pull (Reduction.marked (ofSimple G)) f) = nonbareGraph G f :=
  SimpleGraph.ext (funext fun i => funext fun j =>
    propext (Reduction.inherited_iff (G := ofSimple G) f i j))

theorem marked_eq (G : SimpleGraph V) : Reduction.marked (ofSimple G) = ofSimple (Marks G) := by
  have h : toSimple (Reduction.marked (ofSimple G)) = Marks G :=
    inherited_eq G (Function.Embedding.refl _)
  exact (ofSimple_toSimple _).symm.trans (congrArg ofSimple h)

theorem marked_colourable_iff (G : SimpleGraph V) :
    Reduction.Colourable (Reduction.marked (ofSimple G)) ↔ Colourable (Marks G) := by
  rw [marked_eq, colourable_iff]

theorem minimal_iff (Q : SimpleGraph (Fin n)) : Reduction.Minimal (ofSimple Q) ↔ Minimal Q := by
  constructor
  · intro m
    exact ⟨m.1, fun J le lt => m.2 (ofSimple J) (sub_iff.mpr le)
      (fun rev => (proper_iff_card le).mpr lt (sub_iff.mp rev))⟩
  · intro m
    refine ⟨m.1, ?_⟩
    intro J le proper
    have sub : toSimple J ≤ Q := fun _ _ e => le e
    have lt := (proper_iff_card sub).mp (fun rev => proper (fun _ _ e => rev e))
    exact m.2 _ sub lt

theorem witness_iff (G Q : SimpleGraph (Fin n)) :
    Reduction.Witness (ofSimple G) (ofSimple Q) ↔ Witness G Q := by
  unfold Reduction.Witness Witness
  rw [marked_eq, sub_iff, minimal_iff]

theorem noncolourable_iff_witness (G : SimpleGraph (Fin n)) :
    ¬ Colourable (Marks G) ↔ ∃ Q, Witness G Q := by
  rw [← marked_colourable_iff, Reduction.noncolourable_iff_witness]
  constructor
  · rintro ⟨Q, w⟩
    exact ⟨toSimple Q, (witness_iff _ _).mp (by rw [ofSimple_toSimple]; exact w)⟩
  · rintro ⟨Q, w⟩
    exact ⟨ofSimple Q, (witness_iff _ _).mpr w⟩

/-! The order-67 reduction on SimpleGraph, with labels fixed throughout. -/

theorem degree_split (G : SimpleGraph (Fin n)) (v : Fin n) :
    (Marks G).degree v + bareDegree G v = G.degree v := by
  have h := Reduction.degree_split (ofSimple G) v
  rw [marked_eq, degree_eq, bareDegree_eq, degree_eq] at h
  exact h

/-- Both comparisons use the original labels. No assumption on the Ramsey function. -/
theorem comparison (G : SimpleGraph (Fin n)) (good : Colourable (Marks G)) (keep : Bool) :
    ∃ J : SimpleGraph (Fin n), J.CliqueFree 3 ∧
      ∀ S : Finset (Fin n), J.IsIndepSet (S : Set (Fin n)) → SafeOn G S := by
  obtain ⟨c, hc⟩ := good
  let f := Function.Embedding.refl (Fin n)
  exact ⟨Residual.comparisonGraph G f c hc.1 keep,
    Residual.comparisonGraph_cliqueFree G f c hc keep,
    fun S h => (safe_iff_ambientSafe G S).mpr
      (Residual.ambientSafe_of_comparison_indep G f c hc keep S h)⟩

/-- Facts about this particular output H and this particular input G. -/
structure Reduced (G H : SimpleGraph (Fin 67)) : Prop where
  free : H.CliqueFree 4
  cap : Cap H
  bad : ¬ Colourable (Marks H)
  bare : ∀ ⦃x y⦄, Bare G x y → Bare H x y
  bareDegree_le : ∀ v, bareDegree G v ≤ bareDegree H v
  high : ∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree H v
  highCount_le : highCountOn G ≤ highCountOn H
  marks_le : Marks H ≤ Marks G
  safe : ∀ S, SafeOn H S → SafeOn G S
  witness : ∀ Q, Witness H Q ↔ Witness G Q
  stable : NoSigning H
  diameter : Diameter H
  degree : ∀ v, 6 ≤ H.degree v ∧ H.degree v ≤ 13
  stages : ∃ J : SimpleGraph (Fin 67), Reduction.TrimTo (ofSimple G) (ofSimple J) ∧
    NoSigning J ∧ Reduction.FillTo (ofSimple J) (ofSimple H)

theorem reduce67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) (cap : Cap G)
    (bad : ¬ Colourable (Marks G)) :
    ∃ H : SimpleGraph (Fin 67), Reduced G H := by
  obtain ⟨F, k, c, n, b, d, six, h, le, lift, w, stop, done, deg, J, tr, stable, fill⟩ :=
    Reduction.reduce67 (ofSimple G) ((k4free_iff G).mpr h4) ((cap_iff G).mpr cap)
      (fun col => bad ((marked_colourable_iff G).mp col))
  obtain ⟨H, rfl⟩ : ∃ H, F = ofSimple H := ⟨toSimple F, (ofSimple_toSimple F).symm⟩
  obtain ⟨I, rfl⟩ : ∃ I, J = ofSimple I := ⟨toSimple J, (ofSimple_toSimple J).symm⟩
  rw [highCount_eq, highCount_eq] at h
  rw [marked_eq, marked_eq, sub_iff] at le
  refine ⟨H, (k4free_iff H).mp k, (cap_iff H).mp c,
    fun col => n ((marked_colourable_iff H).mpr col), b, ?_, ?_, h, le,
    fun S hs => (safe_iff G S).mp (lift _ ((safe_iff H S).mpr hs)),
    fun Q => (witness_iff H Q).symm.trans ((w _).trans (witness_iff G Q)),
    (noSigning_iff H).mp stop, (complete_iff H).mp done, ?_,
    I, tr, (noSigning_iff I).mp stable, fill⟩
  · intro v
    rw [← bareDegree_eq, ← bareDegree_eq]
    exact d v
  · exact fun v hv => (high_iff H v).mp (six v ((high_iff G v).mpr hv))
  · intro v
    rw [← degree_eq]
    exact deg v

/-- The same witnesses give the same critical union, even if the number of highs grows. -/
theorem Reduced.accounting {G H : SimpleGraph (Fin 67)} (r : Reduced G H) :
    Reduction.critical (ofSimple H) = Reduction.critical (ofSimple G) ∧
    Reduction.active (ofSimple H) = Reduction.active (ofSimple G) ∧
    Reduction.supportSize (ofSimple H) = Reduction.supportSize (ofSimple G) ∧
    Reduction.criticalExcess (ofSimple H) = Reduction.criticalExcess (ofSimple G) ∧
    Reduction.potential (ofSimple H) = Reduction.potential (ofSimple G) ∧
    Reduction.inducedExcess (ofSimple H) ≤ Reduction.inducedExcess (ofSimple G) ∧
    Reduction.debt (ofSimple H) ≤ Reduction.debt (ofSimple G) ∧
    Reduction.bareExcess (ofSimple G) ≤ Reduction.bareExcess (ofSimple H) := by
  have w (Q) : Reduction.Witness (ofSimple H) Q ↔ Reduction.Witness (ofSimple G) Q := by
    have eq := (witness_iff H (toSimple Q)).trans
      ((r.witness _).trans (witness_iff G _).symm)
    rw [ofSimple_toSimple] at eq
    exact eq
  have sub : Reduction.Sub (Reduction.marked (ofSimple H)) (Reduction.marked (ofSimple G)) := by
    rw [marked_eq, marked_eq, sub_iff]
    exact r.marks_le
  exact ⟨Reduction.critical_eq w, Reduction.active_eq w, Reduction.transfer_counts w r.bare sub⟩

end Erdos151.Order67.Adapters
