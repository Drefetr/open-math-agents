import order67_lean.master.Eight36
import order67_lean.master.BusyApply36
import order67_lean.master.PlainRange36
import order67_lean.master.Plain36_22_1_1_0_1350
import order67_lean.master.Plain36_22_1_1_1352_1354
import order67_lean.master.Plain36_22_1_1_1356_1358
import order67_lean.master.Plain36_24_1_1_1360_1362
import order67_lean.master.Plain36_24_1_1_1364_1364
import order67_lean.master.Plain36_26_1_1_1366_1366
import order67_lean.master.Plain36_26_1_1_1370_1370
import order67_lean.master.BusyCert36_26_1374_9
import order67_lean.master.BusyCert36_26_1378_7
import order67_lean.master.BusyCert36_26_1382_8
import order67_lean.master.BusyCert36_24_1368_9
import order67_lean.master.BusyCert36_24_1372_6
import order67_lean.master.BusyCert36_24_1376_6
import order67_lean.master.BusyCert36_24_1380_6
import order67_lean.master.BusyCert36_24_1384_7
import order67_lean.master.BusyCert36_24_1372_9_1
import order67_lean.master.BusyCert36_24_1376_8_2
import order67_lean.master.BusyCert36_24_1376_7_1
import order67_lean.master.BusyCert36_24_1380_9_2
import order67_lean.master.BusyCert36_24_1380_7_1
import order67_lean.master.BusyCert36_22_1362_9
import order67_lean.master.BusyCert36_22_1390_7

namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem busy_range36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52)
    (eight : Busy.CapDoubles G 8)
    (seven : shortfall G (active G) ≤ 1 → Busy.CapDoubles G 7) :
    SmallCase G := by
  obtain ⟨v,limit⟩ := pure_range36 l f stop done h fl p hi
  exact apply_busy36 l f stop done h fl p v limit eight seven
    charge22_1_1_0_1350
    charge22_1_1_1352_1354
    charge22_1_1_1356_1358
    charge24_1_1_1360_1362
    charge24_1_1_1364_1364
    charge26_1_1_1366_1366
    charge26_1_1_1370_1370
    Busy.charge26_1374_9
    Busy.charge26_1378_7
    Busy.charge26_1382_8
    Busy.charge24_1368_9
    Busy.charge24_1372_6
    Busy.charge24_1376_6
    Busy.charge24_1380_6
    Busy.charge24_1384_7
    Busy.charge24_1372_9_1
    Busy.charge24_1376_8_2
    Busy.charge24_1376_7_1
    Busy.charge24_1380_9_2
    Busy.charge24_1380_7_1
    Busy.charge22_1362_9
    Busy.charge22_1390_7

theorem pure_small36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (c : crossing G = 0) (hi : exc (J G) ≤ 52) : SmallCase G := by
  have p := exterior_of_zero f stop done h c
  exact busy_range36 l f stop done h fl p hi (atMostEight f done p) (atMostSeven f done p)

end Erdos151.Order67.Master.Spend36
