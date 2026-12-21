import order67_lean.master.NineBound30
import order67_lean.master.NineTest30x0
import order67_lean.master.NineTest30x2
import order67_lean.master.NineTest30x8
import order67_lean.master.NineTest30x9
import order67_lean.master.NineTest30x12
import order67_lean.master.OrderThirty

/-! At order thirty the two incidence prices force at least 132 edges.
No ambient degree distribution or high-count constraint is needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33
variable {G Q : Host}

namespace Thirty
open PathRank

theorem certified : Checks := by
  simp only [Checks,book,List.all_append,checked0,checked1,checked2,checked3,checked4,
    checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,Bool.and_self]

end Thirty

theorem floor30_strong (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) : 24 ≤ exc Q := by
  have lo := order30_floor a f w (by omega) (by omega)
  have even := LowerDensity.even_exc Q
  by_cases e : exc Q = 22
  · exact (exclude22at30 a f w n e (Thirty.nine_bound Thirty.certified a f w n e)).elim
  omega

theorem order30_edges132 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) : 132 ≤ edges Q := by
  have := floor30_strong a f w n
  rw [exc,twice_edges,n] at this
  omega

theorem support30_strong (a : Local) (f : Facts G) (n : supportSize G = 30) :
    24 ≤ exc (J G) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have nq := (f.span (by omega) Q w).trans n
  exact Int.not_lt_of_ge (Int.le_trans (floor30_strong a f w nq) (exc_le f.free w)) small

end Erdos151.Order67.Master
