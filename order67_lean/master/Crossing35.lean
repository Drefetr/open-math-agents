import order67_lean.master.Order32
import order67_lean.master.Tight35
import order67_lean.master.Five35Exclude
import order67_lean.master.SmallExclude35
import order67_lean.master.Seven35Exclude

/-! A small positive cut has one mixed vertex. With 31 actives
use the inactive low. With 32, the individual order-32 floor
meets the lower endpoint of the mixed-high comparison. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem crossing35 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) : crossing G = 0 ∧ supportSize G = 32 := by
  have top := f.top
  obtain ⟨db,hi,_,ranges⟩ := tight35 a l f stop done h fl
  have band := ranges few
  rcases small_cut_bounds f.free f.cap stop done few with z|⟨five,_,size⟩
  · exact ⟨z.1,by omega⟩
  exfalso
  by_cases small : supportSize G = 31
  · exact exclude_small31 f l a.paths stop done fl h small band few
  have sz : supportSize G = 32 := by omega
  have lo := support32_floor a f sz
  by_cases low : exc (J G) ≤ 24
  · exact exclude_mixed35 f l a.paths stop done h sz low five few (by omega)
  have := f.even
  exact exclude_mixed35_large f l a.paths fl stop done h sz five few db (by omega)

end Erdos151.Order67.Master
