import Order67ThirteenHighTwelveMaximumCutLabels
import Order67TriangleFreeAtlasCoverage

/-! Triangle-free cut graphs have independent selected-row masks. -/
namespace Erdos151.Order67.RankTwelveSupport
open SimpleGraph

theorem indexed_cut_row_mask_independent {r w : Nat} (hw : r+w=13)
    (B : SimpleGraph (Fin r)) (m : Fin w → Nat)
    (hTri : AtlasTriangleFree (indexedCut hw B m))
    (j : Fin w) (a b : Fin r) (hab : B.Adj a b) :
    ¬ ((m j).testBit a = true ∧ (m j).testBit b = true) := by
  intro h
  have hEq (u v : Fin r ⊕ Fin w) :
      (indexedCut hw B m).Adj (cutIndex hw u) (cutIndex hw v) ↔
        (cutGraph B m).Adj u v := by
    change (cutGraph B m).Adj ((cutIndex hw).symm (cutIndex hw u))
      ((cutIndex hw).symm (cutIndex hw v)) ↔ _
    simp
  apply hTri (cutIndex hw (Sum.inl a)) (cutIndex hw (Sum.inl b)) (cutIndex hw (Sum.inr j))
  · exact (hEq _ _).mpr hab
  · exact (hEq _ _).mpr h.2
  · exact (hEq _ _).mpr h.1

#print axioms indexed_cut_row_mask_independent
end Erdos151.Order67.RankTwelveSupport
