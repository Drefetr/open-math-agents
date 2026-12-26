import Peak179
import DeletionEdges

/-! A bare edge joining two deleted vertices is counted once, by the
    earlier endpoint. The extra price counts edges from a deleted
    vertex to an active survivor. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n k : ℕ} {p : ℤ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {D : Fin n → Finset (Fin n)} {z : Fin n}

theorem Series.crossing21 (s : Series 21 20 16 G T z D univ k p) :
    0 ≤ ∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y - into (bare G) univ y -
      into (bare G) (univ \ liveSet G univ) y) := by
  have bareRow (x) : into (bare G) univ x = ((cutRow G x).b : ℤ) := by
    rw [into_card]; rfl
  have offRow (x) : into (bare G) (univ \ liveSet G univ) x = ((cutRow G x).h : ℤ) := by
    rw [root_live,row_h,into_card]; rfl
  simp only [bareRow,offRow]
  rw [s.bareCrossing]
  exact sum_nonneg fun x _ => into_nonneg _ _ x

#print axioms Series.crossing21
end
end Erdos151.Adaptive
