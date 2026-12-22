import order67_lean.master.SlotApply37
import order67_lean.master.SlotCert37Band0
import order67_lean.master.SlotCert37Band1
import order67_lean.master.SlotCert37Band2
import order67_lean.master.SlotCert37Band3
import order67_lean.master.SlotCert37Band4
import order67_lean.master.SlotCert37Band5
import order67_lean.master.SlotCert37Band6
import order67_lean.master.SlotCert37Band7
import order67_lean.master.SlotCert37Band8
import order67_lean.master.SlotCert37Band9
import order67_lean.master.SlotCert37Band10
import order67_lean.master.SlotCert37Band11
import order67_lean.master.SlotCert37Band12
import order67_lean.master.SlotCert37Band13

/-! At excess twenty-four, a deficient low vertex costs at least one
unit of debt. Eliminate all nine possible widths in that case. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 LowerPrices Lower33 Sloped.Slots Conflict37
variable {G : Host}

theorem tight24_of_bound (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (eq : exc (J G) = 24) (ub : debt G ≤ 57) (base : B G ≤ 32)
    (lo : 1364 ≤ Selection.width G) (hi : Selection.width G ≤ 1396) :
    debt G = 24 := by
  have lower := internal_le_debt f.free f.cap
  by_contra bad
  exact apply_slots37 a l f stop done h fl p eq (by omega) ub base lo hi
    charge24_1364_16_0 charge24_1368_16_0 charge24_1372_16_6
    charge24_1372_5_0 charge24_1376_16_7 charge24_1376_6_6
    charge24_1376_5_5 charge24_1376_4_0 charge24_1380_16_8
    charge24_1380_7_0 charge24_1384_16_0 charge24_1388_16_0
    charge24_1392_16_0 charge24_1396_16_0

end Erdos151.Order67.Master.Spend37
