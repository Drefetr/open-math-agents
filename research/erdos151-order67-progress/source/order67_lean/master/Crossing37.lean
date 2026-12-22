import order67_lean.master.Exterior37
import order67_lean.master.H37Small
import order67_lean.master.Floor30Strong
import order67_lean.master.FrontBound37
import order67_lean.master.Wide37Counts
import order67_lean.master.Tight37

/-! Reduction to the pure exterior, a unique mixed vertex, or a
crossing of size at least eight. At a unique mixed vertex the
individual order-thirty floor leaves at least 29 units of debt. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem crossing37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28) :
    (Spend37.Exterior G ∧ 24 ≤ exc (J G) ∧ exc (J G) ≤ 52 ∧ debt G ≤ 57) ∨
    (exc (J G) ≤ 28 ∧ supportSize G = 30 ∧ count (Initial34.mixed G) = 1 ∧ 29 ≤ debt G) ∨
    (exc (J G) ≤ 28 ∧ 8 ≤ crossing G ∧ 22 ≤ exc (J G) ∧ count (exposed G) ≤ 6) := by
  have lo := support22 a f fl (by have := f.top; omega)
  obtain ⟨db,hi,cap⟩ := tight37 a l f stop done h fl lo
  by_cases few : crossing G ≤ 7
  · rcases smallCut37 a l f stop done h fl few db with ⟨c,sz⟩|⟨five,sz,small⟩
    · exact .inl ⟨Spend37.exterior_of_zero f stop done h c,support30_strong a f sz,hi,db⟩
    have pos := support30_strong a f sz
    have one := small_cut_bounds f.free f.cap stop done few
    have inactive := Across.inactive_count f.free f.cap
    have exposed := Wide37.exposed_count f done
    have charge := crossing_identity f.free
    have bound := full_le_debt f.free f.cap
    exact .inr (.inl ⟨small,sz,by omega,by omega⟩)
  have many : 8 ≤ crossing G := by omega
  exact .inr (.inr ⟨cap many,many,lo,front_size37 a l f stop done h fl lo (cap many) db many⟩)

end Erdos151.Order67.Master
