import order67_lean.master.Crossing38
import order67_lean.master.Pair34Apply
import order67_lean.master.PureFinal38

/-! Once the exterior is pure, high excess is impossible by the pair
bounds. At lower excess every minimal witness spans the active set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

theorem exclude38 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 38) : False := by
  obtain ⟨p,sz,lo,hi⟩ := crossing38 a l f stop done h fl
  by_cases many : 34 ≤ exc (J G)
  · exact Spend38.nonspan34 l f stop done h p fl many hi
  have span := Spend38.span38 f sz fl (by omega) (fun _ w n => floor125 a f w n)
  exact Spend38.excludeWide l f stop done (Or.inl h) p span (by omega) hi

end Erdos151.Order67.Master
