import Order67Generalisation12Inherited
import Order67Generalisation12RawPhysical
import Order67Generalisation12Ceiling

/-! Two-stage weighted reduction for thirteen highs. All outstanding estimates
are for labelled graphs of smaller safe cap, including the cap-eleven ceiling. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open scoped Classical
namespace Generalisation12.Luna

/-- For proving a row we can require every marked edge to have a triangle witness. -/
def ReducedRows (P : Stage) (qmin qmax : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (L : LabelledGraph V)
    [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj],
    ChildClass L (P.s - 1) →
    (∀ x y, (markedGraph L).Adj x y → ∃ z, L.graph.Adj z x ∧ L.graph.Adj z y) →
    qmin ≤ Fintype.card V → Fintype.card V ≤ qmax →
    (Fintype.card V = qmin → highCount L ≤ 12) →
    rawFloor P (Fintype.card V) ≤ scaledPotential 100 31 L

theorem weightedRows_of_reduced {P : Stage} {a b : Nat}
    (rows : ReducedRows P a b) : WeightedRows P a b := by
  intro V _ _ L _ _ cls lo hi small
  refine le_trans (rows (pruneUnwitnessed L) ?_
    (fun _ _ => marked_edges_pruned_witnessed L) lo hi ?_)
    (scaledPotential_prune_le L (by decide))
  · refine ⟨CliqueFree.anti (prune_graph_le L) cls.1,
      fun T ht => cls.2.1 T ((safe_prune_iff L T).mp ht), ?_, fun v => ?_⟩
    · rw [highCount_prune_eq]
      exact cls.2.2.1
    · rw [forbidden_degree_prune_eq]
      exact cls.2.2.2 v
  · rw [highCount_prune_eq]
    exact small

#print axioms weightedRows_of_reduced

theorem exclude60 (ceiling : Ceiling 11 52) (rows : WeightedRows rawStage60 48 52)
    (G : SimpleGraph (Fin 60)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 12)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False :=
  physical_exclusion rawStage60 G rfl (by decide) (by decide) (by decide)
    48 52 (-23760) 85892 (fun hd hb' h10 hk hp hq => raw_row60 hd hb' h10 hk hp hq)
    (by intro H hH; omega) (Or.inl ceiling) rows h4 cap hc hb

theorem ceiling59 (ceiling : Ceiling 11 52) (rows : WeightedRows rawStage60 48 52) :
    Ceiling 12 59 := by
  intro V _ _ L _ _ cls
  exact ceiling59_of_original60 (exclude60 ceiling rows) L cls.1 cls.2.1 cls.2.2.1 cls.2.2.2

theorem exclude67 (ceiling : Ceiling 12 59) (rows : WeightedRows rawStage67 55 59)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False :=
  physical_exclusion rawStage67 G rfl (by decide) (by decide) (by decide)
    55 59 (-15904) 66054 (fun hd hb' h10 hk hp hq => raw_row67 hd hb' h10 hk hp hq)
    (by intro H hH; omega) (Or.inl ceiling) rows h4 cap hc hb

private theorem induced_edges_le {V : Type} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (A : Finset V)
    (J : SimpleGraph ↥A) [DecidableRel J.Adj]
    (lift : ∀ x y, J.Adj x y → Q.Adj x.val y.val) :
    J.edgeFinset.card ≤ Q.edgeFinset.card := by
  let f : A ↪ V := Function.Embedding.subtype _
  have sub : J.edgeFinset.map f.sym2Map ⊆ Q.edgeFinset := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    induction a using Sym2.inductionOn with
    | _ x y =>
      have h : Q.Adj (f x) (f y) := lift x y (mem_edgeFinset.mp ha)
      exact mem_edgeFinset.mpr h
  simpa only [card_map] using card_le_card sub

/-- The last floor persists at every larger order by restricting the inherited
labels. Both coefficients in 69e + 31B are positive. -/
theorem extend_rows {P : Stage} {a b c : Nat} (hab : a < b) (hb : childMax P = b)
    (rows : WeightedRows P a b) : WeightedRows P a c := by
  intro V _ _ L _ _ cls lo _ small
  by_cases inside : Fintype.card V ≤ b
  · exact rows L cls lo inside small
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (s := (univ : Finset V)) (n := b) (by rw [card_univ]; omega)
  have size : Fintype.card {x // x ∈ A} = b := by rw [Fintype.card_coe,ha]
  have child : ChildClass (induceLabelled L A) (P.s - 1) := by
    refine ⟨(L.graph.cliqueFree_induce_iff _ _).mpr (fun t _ => cls.1 t),
      fun T ht => ?_,(highCount_induce_le L A).trans cls.2.2.1,
      forbidden_degree_cap_induce L A cls.2.2.2⟩
    have h := cls.2.1 _ (safe_induced_lift L A T ht)
    rwa [card_map] at h
  have h := rows (induceLabelled L A) child (by omega) (by omega) (by intro h; omega)
  have eq : rawFloor P (Fintype.card V) = rawFloor P (Fintype.card {x // x ∈ A}) := by
    unfold rawFloor
    rw [size,hb,min_eq_right (by omega : b ≤ Fintype.card V),min_self]
  rw [eq]
  refine h.trans ?_
  rw [scaledPotential_100_31_eq_69_edges_add_31_forbidden,
    scaledPotential_100_31_eq_69_edges_add_31_forbidden]
  have hG : (induceLabelled L A).graph.edgeFinset.card ≤ L.graph.edgeFinset.card :=
    induced_edges_le L.graph A (induceLabelled L A).graph (fun _ _ h => h)
  have hB : (induceLabelled L A).forbidden.edgeFinset.card ≤ L.forbidden.edgeFinset.card :=
    induced_edges_le L.forbidden A (induceLabelled L A).forbidden (fun _ _ h => h)
  omega

#print axioms extend_rows

theorem ceiling59_of_wide (rows : WeightedRows wideStage60 48 53) :
    Ceiling 12 59 := by
  intro V _ _ L _ _ cls
  refine ceiling59_of_original60 ?_ L cls.1 cls.2.1 cls.2.2.1 cls.2.2.2
  intro G
  exact physical_exclusion wideStage60 G rfl (by decide) (by decide) (by decide)
    48 59 (-23760) 85892 (fun hd hb h10 hk hp hq => wide_row60 hd hb h10 hk hp hq)
    (by intro H hH; omega) (Or.inr rfl) (extend_rows (a := 48) (b := 53) (c := 59) (by decide) (by decide) rows)

theorem wide_exclude67 (rows : WeightedRows wideStage67 55 60)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False :=
  physical_exclusion wideStage67 G rfl (by decide) (by decide) (by decide)
    55 66 (-78884) 325339 (fun hd hb' h10 hk hp hq => wide_row67 hd hb' h10 hk hp hq)
    (by intro H hH; omega) (Or.inr rfl) (extend_rows (a := 55) (b := 60) (c := 66) (by decide) (by decide) rows) h4 cap hc hb

#print axioms exclude60
#print axioms ceiling59
#print axioms exclude67
#print axioms ceiling59_of_wide
#print axioms wide_exclude67
end Generalisation12.Luna
end Erdos151.Order67
