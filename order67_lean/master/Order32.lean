import order67_lean.master.Lower
import order67_lean.master.Eleven24
import order67_lean.master.Path32

/-! The individual order-32 witness bound transfers to induced excess
by spanning in the small excess range. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
variable {G Q : Host}

theorem order32_floor (a : Local) (f : Facts G)
    (w : Witness G Q) (n : order Q = 32) : 22 ≤ exc Q := by
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  apply Int.le_of_not_gt
  intro lo
  have kq := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words Q kq w.2).admission path_census kq w.2).cover kq w.2.1
  exact path32 a f.free f.cap w n (by omega) (eleven24 f w cov)

theorem order32_edges (a : Local) (f : Facts G)
    (w : Witness G Q) (n : order Q = 32) : 139 ≤ edges Q := by
  have h := order32_floor a f w n
  rw [exc,twice_edges,n] at h
  omega

theorem support32_floor (a : Local) (f : Facts G) (size : supportSize G = 32) :
    22 ≤ exc (J G) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  exact Int.not_lt_of_ge (Int.le_trans
    (order32_floor a f w ((f.span (by omega) Q w).trans size))
    (exc_le f.free w)) small

end Erdos151.Order67.Master
