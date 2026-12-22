import order67_lean.master.PriceRoot33
import order67_lean.master.PurePrices

/-! In the pure branch all widths on the two excess levels are covered.
No assumptions about the number of ambient edges are needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

/-- The omission gain is used only at excess eighteen, where every
individual witness consists of all of the active marked edges. -/
theorem price_roots (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 33) (p : Pure33 G) :
    PurePrices.RootBound G (decide (exc (J G) = 18)) := by
  apply PriceRoot33.high_fee f stop done h p a.paths l.nine l.ten
  intro level
  have e := of_decide_eq_true level
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have jw : Witness G (J G) := by rw [← exhaust f e w]; exact w
  exact fun _ hx hit => p.omit_direct f e jw a hx hit

theorem pure_range (l : Lower) (f : Facts G) (stop : NoSigning G) (p : Pure33 G) :
    (exc (J G) = 18 ∨ exc (J G) = 20) ∧
    1341 ≤ Selection.width G ∧ Selection.width G ≤ 1452 ∧
    (Selection.width G - exc (J G)) % 4 = 0 := by
  refine ⟨?_,PriceRoot33.width_floor f stop p l.nine l.ten,PriceRoot33.width_ceiling f p,?_⟩
  · have hi := p.levels
    unfold quiet33 at hi
    omega
  have := pure_width f.free p
  have := f.even
  omega

end Erdos151.Order67.Master
