import order67_lean.master.Low36Check
import order67_lean.master.Low36Width
import order67_lean.master.Low36Band26x1370
import order67_lean.master.Low36Band26x1472
import order67_lean.master.Low36Band32x1334
import order67_lean.master.Low36Band32x1354
import order67_lean.master.Low36Band32x1358
import order67_lean.master.Low36Band32x1362
import order67_lean.master.Low36Band32x1366
import order67_lean.master.Low36Band32x1472

/-! The low-only case through excess 32. In both ranges of marked cuts
one of the 31 lows lies outside the active set. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

namespace Low36

theorem early (f : Facts G) (l : Lower) (a : Local) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (dh : debt G ≤ 57)
    (p : Data G 27 26) : False := by
  have maxW := p.width
  have minW := (Selection.width_even G).1
  rcases Int.le_total (Selection.width G) 1370 with left|right
  · exact exclude l f stop done p a.paths fl dh (by decide) minW left Band26x1370.check
  exact exclude l f stop done p a.paths fl dh (by decide) right maxW Band26x1472.check

theorem middle (f : Facts G) (l : Lower) (a : Local) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (dh : debt G ≤ 57)
    (five : 5 ≤ crossing G) (lo : 28 ≤ exc (J G)) (hi : exc (J G) ≤ 32)
    (p : Data G 33 32) : False := by
  have bottom := low_width f stop l p.hi p.size p.pure dh five lo hi
  have maxW := p.width
  by_cases b : Selection.width G ≤ 1334
  · exact exclude l f stop done p a.paths fl dh (by decide) bottom b Band32x1334.check
  by_cases c : Selection.width G ≤ 1354
  · exact exclude l f stop done p a.paths fl dh (by decide) (by omega) c Band32x1354.check
  by_cases d : Selection.width G ≤ 1358
  · exact exclude l f stop done p a.paths fl dh (by decide) (by omega) d Band32x1358.check
  by_cases e : Selection.width G ≤ 1362
  · exact exclude l f stop done p a.paths fl dh (by decide) (by omega) e Band32x1362.check
  by_cases g : Selection.width G ≤ 1366
  · exact exclude l f stop done p a.paths fl dh (by decide) (by omega) g Band32x1366.check
  exact exclude l f stop done p a.paths fl dh (by decide) (by omega) maxW Band32x1472.check

end Low36

theorem exclude_low36_many (f : Facts G) (l : Lower) (a : Local) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 36)
    (sz : supportSize G = 30) (pure : Small35.Pure G) (many : 8 ≤ crossing G)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 32) (dh : debt G ≤ 57) : False := by
  by_cases early : exc (J G) ≤ 26
  · exact Low36.early f l a stop done fl dh
      (Low36.many_geometry f h sz early lo pure many (by omega))
  have := f.even
  exact Low36.middle f l a stop done fl dh (by omega) (by omega) hi
    (Low36.many_geometry f h sz hi lo pure many (by omega))

end Erdos151.Order67.Master
