import Mathlib.Combinatorics.SimpleGraph.Finite
import Order67FourFiveSeventeenTriangleFreeTwelveSearch

/-! The edge budget leaves only five width-four rows and at most one width-five row. -/
namespace Erdos151.Order67

open SimpleGraph

private theorem seventeen_triangle_free_near_edges (i : Fin 14) :
    i.val ∈ [1, 2, 3] →
    (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card =
      if i.val = 1 then 1 else 2 := by
  revert i
  decide +kernel

theorem seventeen_triangle_free_twelve_widths_of_budget
    {farEdges : Nat} (hFar : farEdges = 20 ∨ farEdges = 21) (i : Fin 14) (hi : i.val ∈ [1, 2, 3])
    (w : Fin 5 → Nat) (hMin : ∀ j, 4 ≤ w j)
    (hBudget : farEdges + (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card +
      ((List.finRange 5).map w).sum ≤ 42) :
    (List.finRange 5).map w ∈ seventeenOutsideWidths farEdges i.val := by
  rw [seventeen_triangle_free_near_edges i hi] at hBudget
  change farEdges + (if i.val = 1 then 1 else 2) + (w 0 + (w 1 + (w 2 + (w 3 + (w 4 + 0))))) ≤ 42 at hBudget
  change [w 0, w 1, w 2, w 3, w 4] ∈ _
  have h0 := hMin 0
  have h1 := hMin 1
  have h2 := hMin 2
  have h3 := hMin 3
  have h4 := hMin 4
  rcases hFar with rfl | rfl <;> by_cases hI : i.val = 1 <;>
    simp [seventeenOutsideWidths, hI] at hBudget ⊢ <;> omega

theorem seventeen_triangle_free_twelve_atlas_edges {far : Array Nat}
    (hFar : far ∈ triangleFreeTwelveLowGraphs) :
    (atlasGraphOfRows (n := 12) far).edgeFinset.card = 20 ∨
      (atlasGraphOfRows (n := 12) far).edgeFinset.card = 21 := by
  simp only [triangleFreeTwelveLowGraphs, List.mem_cons, List.not_mem_nil, or_false] at hFar
  rcases hFar with rfl | rfl | rfl <;> decide +kernel

end Erdos151.Order67
