import order67_lean.master.H39MixedCheck
import order67_lean.master.H39MixedBand24x1306
import order67_lean.master.H39MixedBand24x1354
import order67_lean.master.H39MixedBand24x1364
import order67_lean.master.H39MixedBand24x1370
import order67_lean.master.H39MixedBand24x1374
import order67_lean.master.H39MixedBand24x1378
import order67_lean.master.H39MixedBand24x1382
import order67_lean.master.H39MixedBand24x1390
import order67_lean.master.H39MixedBand24x1490

/-! With 39 highs, the order floor forces all lows to be active. A positive
cut of size at most seven gives exactly one mixed high. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem smallCut39 (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 39) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (lo : 28 ≤ exc (J G)) :
    crossing G = 0 ∧ supportSize G = 28 := by
  have top := f.top
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,one,_⟩
  · exact ⟨zero.1,by omega⟩
  exfalso
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : supportSize G = 28 :=
    Nat.le_antisymm (by omega) (Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w))
  obtain ⟨data,start,last,_⟩ := H39Mixed.geometry (z := 33) (top := 24)
    f stop h size (by decide) (by decide) (by omega) five few one
  have run := @H39Mixed.exclude G 33 24
  by_cases w0 : Selection.width G ≤ 1306
  · exact @run 0 1306 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1306.check
  by_cases w1 : Selection.width G ≤ 1354
  · exact @run 1306 1354 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1354.check
  by_cases w2 : Selection.width G ≤ 1364
  · exact @run 1354 1364 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1364.check
  by_cases w3 : Selection.width G ≤ 1370
  · exact @run 1364 1370 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1370.check
  by_cases w4 : Selection.width G ≤ 1374
  · exact @run 1370 1374 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1374.check
  by_cases w5 : Selection.width G ≤ 1378
  · exact @run 1374 1378 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1378.check
  by_cases w6 : Selection.width G ≤ 1382
  · exact @run 1378 1382 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1382.check
  by_cases w7 : Selection.width G ≤ 1390
  · exact @run 1382 1390 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1390.check
  exact @run 1390 1490 l f stop done data fl
      (by omega) (by omega) H39Mixed.Band24x1490.check

end Erdos151.Order67.Master
