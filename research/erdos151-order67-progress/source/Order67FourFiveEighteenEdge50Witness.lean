import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sublists
import Order67TriangleFreeAtlasEightBase

/-! An explicit upper witness for the minimum size of an order-eighteen `(4,5)` graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- First 50-edge graph in McKay's order-eighteen extremal `(4,5)` list. -/
private abbrev eighteenEdge50Witness : SimpleGraph (Fin 18) :=
  atlasGraphOfRows #[49552, 23584, 158784, 213888, 230145, 46082, 79876, 49673, 213017,
    229528, 40998, 135238, 133218, 66660, 399, 1713, 9048, 6940]

private def noCliqueCheck {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : Nat) : Bool :=
  ((List.finRange n).sublistsLen k).all fun group =>
    !(group.all fun x => group.all fun y => decide (x = y ∨ G.Adj x y))

private theorem clique_free_of_no_clique_check {n k : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (h : noCliqueCheck G k = true) : G.CliqueFree k := by
  unfold noCliqueCheck at h
  intro S hS
  let vertices := (List.finRange n).filter (· ∈ S)
  have hSet : vertices.toFinset = S := by
    ext x
    simp [vertices, List.mem_finRange]
  have hLength : vertices.length = k := by
    have hNodup : vertices.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hNodup, hSet, hS.2]
  have hMember : vertices ∈ (List.finRange n).sublistsLen k :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, hLength⟩
  have hAll : vertices.all (fun x => vertices.all fun y => decide (x = y ∨ G.Adj x y)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    apply decide_eq_true
    by_cases hxy : x = y
    · exact Or.inl hxy
    · have hx' : x ∈ S := hSet ▸ List.mem_toFinset.mpr hx
      have hy' : y ∈ S := hSet ▸ List.mem_toFinset.mpr hy
      exact Or.inr (hS.1 hx' hy' hxy)
  have hCheck := List.all_eq_true.mp h vertices hMember
  rw [hAll] at hCheck
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem four_five_eighteen_edge50_witness : ∃ G : SimpleGraph (Fin 18),
    ∃ _ : DecidableRel G.Adj, G.CliqueFree 4 ∧ Gᶜ.CliqueFree 5 ∧ G.edgeFinset.card = 50 := by
  refine ⟨eighteenEdge50Witness, inferInstance,
    clique_free_of_no_clique_check (by decide +kernel),
    clique_free_of_no_clique_check (by decide +kernel), by decide +kernel⟩

end Erdos151.Order67
