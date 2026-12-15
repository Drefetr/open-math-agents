import Order67G11CoreCover
import Order67Generalisation14DegreeEightAdapter

/-! Apply the maximum degree eight obstruction lemmas to two adjacent
vertices of one critical core. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds RootedColoring G12
open scoped Classical



variable {n s : Nat} {G Q : SimpleGraph (Fin n)} {v : Fin n}

theorem proper_iff_good (Q : SimpleGraph (Fin n)) :
    OMA.TriangleEdgeColorable Q ↔ ∃ c, GoodEdgeColoring Q c := by
  rw [DegreeEight.triangleEdgeColorable_iff]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun a b => c s(a,b),fun a b => congrArg c Sym2.eq_swap,?_⟩
    rintro a b d ab bd da ⟨x,y⟩
    refine hc (x:=a) (y:=b) (z:=d) (k:=c s(b,d)) ⟨ab,da.symm,bd,x,?_,rfl⟩
    exact (congrArg c Sym2.eq_swap).trans y.symm
  rintro ⟨c,sym,h⟩
  refine ⟨Sym2.lift ⟨c,sym⟩,?_⟩
  intro a b d k w
  exact h a b d w.xy w.yz w.xz.symm
    ⟨w.colXY.trans w.colYZ.symm,w.colYZ.trans (w.colXZ.symm.trans (sym a d))⟩

theorem Critical.oma_bad (core : Critical G Q) : ¬OMA.TriangleEdgeColorable Q :=
  fun h => core.no ((proper_iff_good _).mp h)

theorem Critical.oma_del (core : Critical G Q) :
    ∀ e ∈ Q.edgeSet, OMA.TriangleEdgeColorable (Q.deleteEdges {e}) := by
  intro e he
  apply (proper_iff_good _).mpr
  have lt : (Q.deleteEdges {e}).edgeFinset.card < Q.edgeFinset.card := by
    have hem : e ∈ Q.edgeFinset := by simpa using he
    apply card_lt_card
    refine ⟨edgeFinset_mono (Q.deleteEdges_le _),?_⟩
    intro sub
    have h := sub hem
    rcases e with ⟨a,b⟩
    exact (SimpleGraph.deleteEdges_adj.mp (mem_edgeFinset.mp h)).2 (Set.mem_singleton _)
  exact core.minimal _ (Q.deleteEdges_le _) (by
    convert! lt using 1; congr 3; apply Subsingleton.elim)

theorem Critical.not_near (core : Critical G Q) (hv : v ∈ active Q) :
    ¬ DegreeEight.NearBipartite (Q.induce (Q.neighborSet v)) :=
  DegreeEight.core_link_not_near Q core.oma_bad core.oma_del v (by have := core.positive v hv; omega)

theorem Critical.link_heavy (core : Critical G Q) (h : Q.degree v = 8)
    (y : Q.neighborSet v) (hy : 4 ≤ (Q.induce (Q.neighborSet v)).degree y) :
    9 ≤ G.degree y - bareDegree G y := by
  have vy : Q.Adj v y.val := y.property
  have ay := active_of_adj vy
  have av := active_of_adj vy.symm
  have miny := core.positive y.val ay
  have up := core.degree_le y.val
  have order := (Q.card_neighborSet_eq_degree v).trans h
  have mx := DegreeEight.max_degree_four order _ (DegreeEight.link_triangle_free core.four v)
    (core.not_near av) y
  by_contra! bad
  exact DegreeEight.no_codegree_four_core8 Q core.four core.oma_bad core.oma_del vy h
    (by omega) (le_antisymm mx hy)

#print axioms Critical.link_heavy
end Erdos151.Order67.G11Core
