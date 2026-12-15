import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The complement edge count used by the G12 marked-link term.

For a finite simple graph `F` on `h` vertices, the number of nonedges is
`C(h,2) - #F.edgeFinset`, equivalently `#F.edgeFinset + #Fᶜ.edgeFinset = C(h,2)`.
The saturated-link term in the G12 `C` inequality is exactly this nonedge
count, since useful marked contacts are distance-two pairs and every such pair
is a nonedge. -/

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement edge count splits the complete-graph edge count. -/
theorem card_edgeFinset_add_card_compl_edgeFinset (F : SimpleGraph V)
    [DecidableRel F.Adj] :
    #F.edgeFinset + #Fᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hsub : F.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    edgeFinset_mono (by simp)
  have hedge : (Fᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ F.edgeFinset := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [mem_edgeFinset, mem_sdiff, mem_edgeSet, compl_adj, top_adj]
  rw [hedge]
  have hcard := Finset.card_sdiff_add_card_inter
    (⊤ : SimpleGraph V).edgeFinset F.edgeFinset
  rw [Finset.inter_eq_right.mpr hsub,
    card_edgeFinset_top_eq_card_choose_two] at hcard
  omega

#print axioms card_edgeFinset_add_card_compl_edgeFinset
end Erdos151.Order67.G12
