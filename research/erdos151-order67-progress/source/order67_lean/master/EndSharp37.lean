import order67_lean.master.SharpApply37
import order67_lean.master.WideSlots37Band00
import order67_lean.master.WideSlots37Band01
import order67_lean.master.WideSlots37Band02
import order67_lean.master.WideSlots37Band03
import order67_lean.master.WideSlots37Band04
import order67_lean.master.WideSlots37Band05
import order67_lean.master.WideSlots37Band06
import order67_lean.master.WideSlots37Band07
import order67_lean.master.WideSlots37Band08
import order67_lean.master.WideSlots37Band09
import order67_lean.master.WideSlots37Band10
import order67_lean.master.WideSlots37Band11
import order67_lean.master.WideSlots37Band12
import order67_lean.master.WideSlots37Band13
import order67_lean.master.WideSlots37Band14
import order67_lean.master.WideSlots37Band15

/-! All nine congruent widths are impossible at excess and debt 24. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 LowerPrices Lower33 Sloped Conflict37
open scoped Classical
variable {G : Host}

theorem saturated37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (eq : exc (J G) = 24) (dt : debt G = 24)
    (base : B G ≤ 32) (lo : 1364 ≤ Selection.width G) (hi : Selection.width G ≤ 1396) : False :=
  apply_sharp37 a l f stop done h fl p eq dt base lo hi
    WideSlots.charge24_1364_16_0 WideSlots.charge24_1368_16_0 WideSlots.charge24_1372_16_5
    WideSlots.charge24_1372_4_0 WideSlots.charge24_1376_16_8 WideSlots.charge24_1376_4_0
    WideSlots.charge24_1376_5_5 WideSlots.charge24_1376_7_6 WideSlots.charge24_1380_16_10
    WideSlots.charge24_1380_7_0 WideSlots.charge24_1380_9_8 WideSlots.charge24_1384_16_9
    WideSlots.charge24_1384_8_0 WideSlots.charge24_1388_16_0 WideSlots.charge24_1392_16_0
    WideSlots.charge24_1396_16_0

end Erdos151.Order67.Master.Spend37
