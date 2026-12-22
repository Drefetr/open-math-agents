import order67_lean.master.H38Sharp
import order67_lean.master.Wide38Exclude
import order67_lean.master.Wide37Counts
import order67_lean.master.Span38
import order67_lean.master.Tight38
import order67_lean.master.End124

/-! At 38 highs the large-cut prices remove all mixed high vertices.
With no mixed high a large cut requires an inactive low vertex, which
leaves only 28 active vertices. The inactive-vertex prices exclude it. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

theorem crossing38 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 38)
    (fl : WitnessCore.OrderFloor G 28) :
    Spend38.Exterior G ∧ supportSize G = 29 ∧ 26 ≤ exc (J G) ∧ exc (J G) ≤ 52 := by
  have top := f.top
  have lo := late_support a f fl (by omega) (fun _ w n => floor125 a f w n)
  have cap := (bounds38 f stop done h fl (by omega) l.nine l.ten).1
  by_cases few : crossing G ≤ 7
  · obtain ⟨zero,sz⟩ := smallCut38sharp l f stop done h fl few (by omega) (fun _ => lo)
    exact ⟨Spend38.exterior_of_zero f stop done zero,sz,lo,cap⟩
  have many : 8 ≤ crossing G := by omega
  obtain ⟨_,hi,n,_⟩ := tight38 a l f stop done h fl many
  have none : count (Initial34.mixed G) = 0 := by
    by_contra bad
    exact exclude_mixed38 a l f stop done h fl hi many lo n (by omega)
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have low := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have sz : supportSize G = 28 := by
    by_contra bad
    have inactive := Across.inactive_count f.free f.cap
    have exp := Wide37.exposed_count f done
    have := Wide37.cross_upper f (by omega)
    omega
  exact False.elim (inactive38 l f stop done h fl sz (Wide37.allPure none) (by omega) lo)

end Erdos151.Order67.Master
