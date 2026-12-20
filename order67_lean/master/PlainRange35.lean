import order67_lean.master.PlainApply35
import order67_lean.master.Plain35_22_1_1_0_1358
import order67_lean.master.Plain35_22_1_1_1362_1362
import order67_lean.master.Plain35_22_1_1_1366_1366
import order67_lean.master.Plain35_24_1_1_1358_1364
import order67_lean.master.Plain35_24_1_1_1368_1368
import order67_lean.master.Plain35_24_1_1_1372_1372
import order67_lean.master.Plain35_26_1_1_1366_1370
import order67_lean.master.Plain35_28_2_2_1336_1354
import order67_lean.master.Plain35_28_2_2_1356_1364
import order67_lean.master.Plain35_28_2_2_1366_1368
import order67_lean.master.Plain35_34_3_5_1338_1354
import order67_lean.master.Plain35_40_3_5_1310_1336

/-! Cover all widths at internal excess 26 through 42 and trim the
two preceding excess levels with the same interval prices. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem plain_range35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52) :
    Viable (exc (J G)) (debt G) (Selection.width G) ∧ remaining (exc (J G)) (Selection.width G) := by
  exact apply_plain35 l f stop done h fl p hi
    charge22_1_1_0_1358 charge22_1_1_1362_1362 charge22_1_1_1366_1366
    charge24_1_1_1358_1364 charge24_1_1_1368_1368 charge24_1_1_1372_1372
    charge26_1_1_1366_1370 charge28_2_2_1336_1354 charge28_2_2_1356_1364
    charge28_2_2_1366_1368 charge34_3_5_1338_1354 charge40_3_5_1310_1336

end Erdos151.Order67.Master.Spend35
