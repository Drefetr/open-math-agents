import order67_lean.master.OrderThirty
import order67_lean.master.Tight36
import order67_lean.master.Five36Exclude
import order67_lean.master.Seven36Exclude
import order67_lean.master.Low36Exclude
import order67_lean.master.Cut31Exclude

/-! A positive cut of at most seven exposes exactly one vertex.
If it is low the active set has size thirty. Otherwise all 31 lows
are active, and there is one mixed high. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem crossing36 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) : crossing G = 0 ∧ supportSize G = 31 := by
  have top := f.top
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,_,size⟩
  · exact ⟨zero.1,by omega⟩
  exfalso
  have lo := support30_floor a f (by omega) (by omega)
  obtain ⟨db,hi,_,ranges⟩ := tight36 a l f stop done h fl
  have ev := f.even
  by_cases small : supportSize G = 30
  · exact exclude_low36 f l a stop done fl h small five few lo hi db (ranges few)
  have sz : supportSize G = 31 := by omega
  by_cases edge : exc (J G) = 22
  · exact exclude_cut31_22 f l a.paths stop done h sz edge five few
  by_cases low : exc (J G) ≤ 26
  · exact exclude_mixed36 f l a.paths stop done h sz low five few (by omega)
  exact exclude_mixed36_large f l a.paths fl stop done h sz five few db (by omega) hi

end Erdos151.Order67.Master
