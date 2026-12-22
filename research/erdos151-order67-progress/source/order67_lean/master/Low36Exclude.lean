import order67_lean.master.Low36Dispatch
import order67_lean.master.Low36At34
import order67_lean.master.Low36Band34x1472

/-! The remaining small positive cuts with 30 actives. At high excess
a witness still has order at least 28, so no more than three deletions
can contribute to the price of any pure high neighbourhood. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem exclude_low36 (f : Facts G) (l : Lower) (a : Local) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 30) (five : 5 ≤ crossing G) (few : crossing G ≤ 7)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 52) (dh : debt G ≤ 57)
    (band : exc (J G) ≤ 34 ∨ 42 ≤ exc (J G)) : False := by
  have ev := f.even
  by_cases early : exc (J G) ≤ 26
  · exact Low36.early f l a stop done fl dh
      (Low36.geometry f stop done h sz (.inl early) lo five few (by omega))
  by_cases mid : exc (J G) ≤ 32
  · exact Low36.middle f l a stop done fl dh five (by omega) mid
      (Low36.geometry f stop done h sz (.inl mid) lo five few (by omega))
  rcases band with single|late
  · exact Low36.at34 a l f stop done h fl sz five few dh (by omega)
  have p : Low36.Data G 47 34 :=
    Low36.geometry f stop done h sz (.inr (by decide)) lo five few (by omega)
  have width : 1290 ≤ Selection.width G := by
    have lower := @Seven36.lower G f stop l (by omega) five few dh
    have wd := (Selection.width_even G).2
    by_cases c : exc (J G) ≤ 48
    · have := @lower 48 1627 c (by decide) (by decide) (by decide +kernel)
      omega
    have := @lower 52 1875 hi (by decide) (by decide) (by decide +kernel)
    omega
  exact Low36.exclude l f stop done p a.paths fl dh (by decide) width p.width Low36.Band34x1472.check

end Erdos151.Order67.Master
