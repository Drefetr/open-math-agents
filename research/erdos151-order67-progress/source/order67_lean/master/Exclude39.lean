import order67_lean.master.Exclude125
import order67_lean.master.End125
import order67_lean.master.H39Small
import order67_lean.master.Bounds39
import order67_lean.master.Wide39Exclude
import order67_lean.master.PureFinal38

/-! At the upper endpoint all 28 lows are active and every witness
spans. The strict triangle surplus raises the edge floor to 126,
enough to use the pure exterior price even at excess 28. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G Q : Host}

theorem floor126 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28) :
    28 ≤ exc Q := by
  have e : ¬ exc Q ≤ 26 := fun e => Price125.exclude a f w n e (Price125.small a f w n e)
  unfold exc at *
  rw [twice_edges] at e ⊢
  omega

theorem order28_edges126 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28) :
    126 ≤ edges Q := by
  have := floor126 a f w n
  rw [exc,twice_edges,n] at this
  omega

theorem exclude39 (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 39) : False := by
  have span := span39 f h fl
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have lo := Int.le_trans (floor126 a f w ((span Q w).trans (size39 f h fl))) (exc_le f.free w)
  by_cases few : crossing G ≤ 7
  · have hi := bounds39 f stop done h fl few l.nine l.ten
    have zero := (smallCut39 l f stop done h fl few lo).1
    have p := Spend38.exterior_of_zero f stop done zero
    exact Spend38.excludeWide l f stop done (Or.inr h) p span (by omega) hi
  exact exclude_mixed39 l f stop done h fl (by omega) (by omega)

end Erdos151.Order67.Master
