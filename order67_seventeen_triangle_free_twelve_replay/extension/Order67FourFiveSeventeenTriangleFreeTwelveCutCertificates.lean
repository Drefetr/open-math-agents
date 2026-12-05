import Mathlib.Combinatorics.SimpleGraph.Finite
import Order67FourFiveSeventeenTriangleFreeTwelveCases
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W0
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W1
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W2
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W3
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W4
import Order67FourFiveSeventeenTriangleFreeTwelveE20N1W5
import Order67FourFiveSeventeenTriangleFreeTwelveE20N2W0
import Order67FourFiveSeventeenTriangleFreeTwelveE20N3W0

/-! All feasible cuts around the triangle-free twelve-set. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SimpleGraph

theorem seventeen_triangle_free_twelve_outside_excluded
    {far : Array Nat} (hFar : far ∈ triangleFreeTwelveLowGraphs) (i : Fin 14) (hi : i.val ∈ [1, 2, 3])
    {widths : List Nat}
    (hWidths : widths ∈ seventeenOutsideWidths (atlasGraphOfRows (n := 12) far).edgeFinset.card i.val)
    (hEdges : (atlasGraphOfRows (n := 12) far).edgeFinset.card +
      (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[])).edgeFinset.card + widths.sum ≤ 42) :
    seventeenTriangleFreeOutsideSearch far (atlasLevel5Rows[i.val]?.getD #[]) widths = false := by
  simp only [triangleFreeTwelveLowGraphs, List.mem_cons, List.not_mem_nil, or_false] at hFar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hFar with rfl | rfl | rfl <;> rcases hi with hi | hi | hi
  · have hi' : i = ⟨1, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21A).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    exact seventeen_triangle_free_outside21_a
  · have hi' : i = ⟨2, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21A).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    have hNearSize : (atlasGraphOfRows (n := 5) (atlasLevel5Rows[2]?.getD #[])).edgeFinset.card = 2 := by
      decide +kernel
    rw [hNearSize] at hEdges
    change 21 + 2 + 20 ≤ 42 at hEdges
    omega
  · have hi' : i = ⟨3, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21A).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    have hNearSize : (atlasGraphOfRows (n := 5) (atlasLevel5Rows[3]?.getD #[])).edgeFinset.card = 2 := by
      decide +kernel
    rw [hNearSize] at hEdges
    change 21 + 2 + 20 ≤ 42 at hEdges
    omega
  · have hi' : i = ⟨1, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21B).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    exact seventeen_triangle_free_outside21_b
  · have hi' : i = ⟨2, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21B).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    have hNearSize : (atlasGraphOfRows (n := 5) (atlasLevel5Rows[2]?.getD #[])).edgeFinset.card = 2 := by
      decide +kernel
    rw [hNearSize] at hEdges
    change 21 + 2 + 20 ≤ 42 at hEdges
    omega
  · have hi' : i = ⟨3, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows21B).edgeFinset.card = 21 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    have hNearSize : (atlasGraphOfRows (n := 5) (atlasLevel5Rows[3]?.getD #[])).edgeFinset.card = 2 := by
      decide +kernel
    rw [hNearSize] at hEdges
    change 21 + 2 + 20 ≤ 42 at hEdges
    omega
  · have hi' : i = ⟨1, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows20).edgeFinset.card = 20 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    rcases hWidths with rfl | rfl | rfl | rfl | rfl | rfl
    · exact SeventeenE20N1W0.excluded
    · exact SeventeenE20N1W1.excluded
    · exact SeventeenE20N1W2.excluded
    · exact SeventeenE20N1W3.excluded
    · exact SeventeenE20N1W4.excluded
    · exact SeventeenE20N1W5.excluded
  · have hi' : i = ⟨2, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows20).edgeFinset.card = 20 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    exact SeventeenE20N2W0.excluded
  · have hi' : i = ⟨3, by decide⟩ := Fin.ext hi
    subst i
    have hFarSize : (atlasGraphOfRows (n := 12) triangleFreeTwelveRows20).edgeFinset.card = 20 := by
      decide +kernel
    rw [hFarSize] at hWidths hEdges
    simp [seventeenOutsideWidths] at hWidths
    subst widths
    exact SeventeenE20N3W0.excluded

end Erdos151.Order67
