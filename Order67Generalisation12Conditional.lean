import Order67Generalisation12Inherited
import Order67Generalisation12RawPhysical
import Order67Generalisation12Ceiling
import Order67ThirteenHighTwoRanksCutoff
import Order67ThirteenHighElevenBareDegreeTenRound4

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

end Generalisation12.Luna
open Generalisation12.Luna (Ceiling WeightedRows exclude67 ceiling59)

theorem safe_fourteen_thirteen_high_of_weighted_rows
    (ceiling : Ceiling 12 59) (rows : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  apply safe_fourteen_of_thirteen_high_remaining_two_ranks _ _ h4 hc
  · intro F hf hh hn ha _ _ _ _
    exact exclude67 ceiling rows F hf hn hh.le
      (fun v => (bare_degree_le_independence_number F v).trans ha.le)
  · intro F hf hh hn ha _ _ _
    exact exclude67 ceiling rows F hf hn hh.le
      (thirteen_high_rank_eleven_bare_degree_le_ten_round4 hf hh hn ha)

theorem safe_fourteen_thirteen_high_two_stage
    (ceiling : Ceiling 11 52) (rows11 : WeightedRows rawStage60 48 52)
    (rows12 : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_thirteen_high_of_weighted_rows (ceiling59 ceiling rows11) rows12 h4 hc

theorem transversal_thirteen_high_two_stage
    (ceiling : Ceiling 11 52) (rows11 : WeightedRows rawStage60 48 52)
    (rows12 : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_thirteen_high_two_stage ceiling rows11 rows12 h4 hc)

#check safe_fourteen_thirteen_high_two_stage
#check transversal_thirteen_high_two_stage
#print axioms safe_fourteen_thirteen_high_of_weighted_rows
#print axioms safe_fourteen_thirteen_high_two_stage
#print axioms transversal_thirteen_high_two_stage
end Erdos151.Order67
