import Order67TriangleFreeTwelveLowAtlasPhysical
import Order67TriangleFreeTwelveLowAtlasSemantics
import Order67TriangleFreeTwelveLowAtlasS211
import Order67TriangleFreeTwelveLowAtlasS215
import Order67TriangleFreeTwelveLowAtlasS243

/-! The checked atlas of twelve-vertex (3,5) graphs with at most 21 edges. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open SimpleGraph

theorem triangle_free_twelve_low_cuts_covered :
    TriangleFreeTwelveLowCutsCovered (residualTwelveAtlasGraphs triangleFreeTwelveLowGraphs) := by
  unfold TriangleFreeTwelveLowCutsCovered
  intro i hi masks
  dsimp only
  intro hBound hCol hWidth hTotal hFree hFreeC _
  obtain ⟨hRows, hPair, hLeaf⟩ := triangle_free_twelve_root_checks_of_model
    (triangle_free_twelve_outside_complement i hi) hFree hFreeC hBound hWidth hTotal hCol
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h
  · have hIndex : i = ⟨211, by decide⟩ := Fin.ext h
    subst i
    have hBudget : 21 - 3 - (atlasGraphOfRows (n := 8) TriangleFreeTwelveS211.far).edgeFinset.card = TriangleFreeTwelveS211.budget := by
      decide +kernel
    have hOutside : triangleFreeTwelveOutside ⟨211, by decide⟩ = TriangleFreeTwelveS211.outside := by
      decide +kernel
    have hCheckedLeaf : triangleFreeTwelveRootLeaf TriangleFreeTwelveS211.far TriangleFreeTwelveS211.outside
        TriangleFreeTwelveS211.budget (fun j => masks j.val) = true := by
      simpa only [hBudget, hOutside, TriangleFreeTwelveS211.far] using hLeaf
    rw [hOutside]
    exact triangle_free_twelve_cut_iso_of_checks TriangleFreeTwelveS211.rows masks hRows hPair hCheckedLeaf
      TriangleFreeTwelveS211.cutsChecked TriangleFreeTwelveS211.witnessesChecked
  · have hIndex : i = ⟨215, by decide⟩ := Fin.ext h
    subst i
    have hBudget : 21 - 3 - (atlasGraphOfRows (n := 8) TriangleFreeTwelveS215.far).edgeFinset.card = TriangleFreeTwelveS215.budget := by
      decide +kernel
    have hOutside : triangleFreeTwelveOutside ⟨215, by decide⟩ = TriangleFreeTwelveS215.outside := by
      decide +kernel
    have hCheckedLeaf : triangleFreeTwelveRootLeaf TriangleFreeTwelveS215.far TriangleFreeTwelveS215.outside
        TriangleFreeTwelveS215.budget (fun j => masks j.val) = true := by
      simpa only [hBudget, hOutside, TriangleFreeTwelveS215.far] using hLeaf
    rw [hOutside]
    exact triangle_free_twelve_cut_iso_of_checks TriangleFreeTwelveS215.rows masks hRows hPair hCheckedLeaf
      TriangleFreeTwelveS215.cutsChecked TriangleFreeTwelveS215.witnessesChecked
  · have hIndex : i = ⟨243, by decide⟩ := Fin.ext h
    subst i
    have hBudget : 21 - 3 - (atlasGraphOfRows (n := 8) TriangleFreeTwelveS243.far).edgeFinset.card = TriangleFreeTwelveS243.budget := by
      decide +kernel
    have hOutside : triangleFreeTwelveOutside ⟨243, by decide⟩ = TriangleFreeTwelveS243.outside := by
      decide +kernel
    have hCheckedLeaf : triangleFreeTwelveRootLeaf TriangleFreeTwelveS243.far TriangleFreeTwelveS243.outside
        TriangleFreeTwelveS243.budget (fun j => masks j.val) = true := by
      simpa only [hBudget, hOutside, TriangleFreeTwelveS243.far] using hLeaf
    rw [hOutside]
    exact triangle_free_twelve_cut_iso_of_checks TriangleFreeTwelveS243.rows masks hRows hPair hCheckedLeaf
      TriangleFreeTwelveS243.cutsChecked TriangleFreeTwelveS243.witnessesChecked

theorem triangle_free_twelve_low_atlas {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 21) :
    ∃ B ∈ residualTwelveAtlasGraphs triangleFreeTwelveLowGraphs, Nonempty (G ≃g B) :=
  triangle_free_twelve_low_atlas_of_checked_cuts hG hGc hEdges triangle_free_twelve_low_cuts_covered

#print axioms triangle_free_twelve_low_atlas

end Erdos151.Order67
