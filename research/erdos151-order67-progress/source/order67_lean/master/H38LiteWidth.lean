import order67_lean.master.Bounds38
import order67_lean.master.H38Small
namespace Erdos151.Order67.Master.H38Lite
open Reduction Exterior41 LowerPrices Lower33
open private grid_mono from order67_lean.master.Force32Walk
variable {G : Host}
theorem width (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 38) (fl : WitnessCore.OrderFloor G 28)
    (lo : 24 ≤ exc (J G)) (hi : exc (J G) ≤ 26) : 1280 ≤ Selection.width G := by
  have := f.top
  have bound := internal_le_debt f.free f.cap
  have dh := (bounds38 f stop done h fl (by omega) l.nine l.ten).2.1
  have top := grid_mono (d := debt G) (E := 26) (D := 61) f.bottom (by omega) f.even
    (by decide) (by omega) (by decide) hi dh
  have loss : loss32 26 61 ≤ 1624 := by decide +kernel
  have bill := fee_bound f stop (by omega) (by omega) l.nine l.ten
  have nn : 0 ≤ Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    rw [← total_zero]
    apply Exterior41.total_le
    intro v
    have := degree_le f.free f.cap v
    have := degree_split G v
    have t : (List.range 14).all (fun i => decide (0 ≤ fee28 i)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_range.mpr (by omega)))
  omega
end Erdos151.Order67.Master.H38Lite
