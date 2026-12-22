import order67_lean.master.PlainApply36
import order67_lean.master.Plain36_28_2_2_1334_1352
import order67_lean.master.Plain36_28_2_2_1354_1362
import order67_lean.master.Plain36_28_2_2_1364_1368
import order67_lean.master.Plain36_28_2_2_1370_1372
import order67_lean.master.Plain36_28_2_2_1376_1376
import order67_lean.master.Plain36_34_2_3_1338_1358
import order67_lean.master.Plain36_34_2_3_1362_1362
import order67_lean.master.Plain36_36_3_4_1320_1320
import order67_lean.master.Plain36_36_3_4_1324_1328
import order67_lean.master.Plain36_36_3_4_1330_1338
import order67_lean.master.Plain36_36_3_4_1340_1352
import order67_lean.master.Plain36_36_3_4_1356_1356
import order67_lean.master.Plain36_40_3_4_1308_1312
import order67_lean.master.Plain36_40_3_4_1316_1316
import order67_lean.master.Plain36_42_4_5_1304_1316
import order67_lean.master.Plain36_42_4_5_1318_1322
import order67_lean.master.Plain36_42_4_5_1324_1326
import order67_lean.master.Plain36_42_4_5_1328_1330
import order67_lean.master.Plain36_42_4_5_1332_1332
import order67_lean.master.Plain36_42_4_5_1334_1334
import order67_lean.master.Plain36_42_4_5_1336_1338
import order67_lean.master.Plain36_42_4_5_1342_1342
import order67_lean.master.Plain36_46_4_4_1288_1306
import order67_lean.master.Plain36_46_4_4_1308_1318
import order67_lean.master.Plain36_46_4_4_1320_1328
import order67_lean.master.Plain36_46_4_4_1330_1330

namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem pure_range36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52) :
    Viable (exc (J G)) (debt G) (Selection.width G) ∧ exc (J G) ≤ 26 := by
  exact apply_plain36 l f stop done h fl p hi
    charge28_2_2_1334_1352
    charge28_2_2_1354_1362
    charge28_2_2_1364_1368
    charge28_2_2_1370_1372
    charge28_2_2_1376_1376
    charge34_2_3_1338_1358
    charge34_2_3_1362_1362
    charge36_3_4_1320_1320
    charge36_3_4_1324_1328
    charge36_3_4_1330_1338
    charge36_3_4_1340_1352
    charge36_3_4_1356_1356
    charge40_3_4_1308_1312
    charge40_3_4_1316_1316
    charge42_4_5_1304_1316
    charge42_4_5_1318_1322
    charge42_4_5_1324_1326
    charge42_4_5_1328_1330
    charge42_4_5_1332_1332
    charge42_4_5_1334_1334
    charge42_4_5_1336_1338
    charge42_4_5_1342_1342
    charge46_4_4_1288_1306
    charge46_4_4_1308_1318
    charge46_4_4_1320_1328
    charge46_4_4_1330_1330

end Erdos151.Order67.Master.Spend36
