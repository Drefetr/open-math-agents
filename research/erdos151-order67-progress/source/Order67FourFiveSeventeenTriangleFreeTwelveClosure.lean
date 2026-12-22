import Order67FourFiveSeventeenTriangleFreeTwelveCutCertificates
import Order67FourFiveSeventeenTriangleFreeTwelveLabeling
import Order67FourFiveSeventeenTriangleFreeTwelveSearchPhysical

/-! Rule out extending a sparse triangle-free twelve-set to an order-seventeen `(4,5)` graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

theorem seventeen_triangle_free_twelve_excluded_of_atlas (hAtlas : TriangleFreeTwelveLowRowsCovered)
    {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 42)
    (Q : Finset (Fin 17)) (hSize : Q.card = 12) (hTri : G.CliqueFreeOn (Q : Set (Fin 17)) 3) : False := by
  obtain ⟨far, i, eS, eN, hFar, hi, hSeparate, hNear, hOutside, hMin, hBudget⟩ :=
    seventeen_twelve_physical_cut_labeled hAtlas hG hGc Q hSize hTri hEdges
  let w (j : Fin 5) := (residualRootLabeledSelection G eS eN j.val).card
  let widths := (List.finRange 5).map w
  have hWidths := seventeen_triangle_free_twelve_widths_of_budget
    (seventeen_triangle_free_twelve_atlas_edges hFar) i hi w hMin hBudget
  have hWidth (j : Fin 5) : w j = widths[j.val]?.getD 0 := by
    simp only [widths, ← List.ofFn_eq_map, List.getElem?_ofFn, dif_pos j.isLt, Option.getD_some]
  have hActual := seventeen_triangle_free_outside_search_physical hG hGc (widths := widths)
    hSeparate hNear hOutside hWidth
  rw [seventeen_triangle_free_twelve_outside_excluded hFar i hi hWidths hBudget] at hActual
  contradiction

end Erdos151.Order67
