import order67_lean.master.PureWideRange38
import order67_lean.master.PureLate38
import order67_lean.master.Early38Price0
import order67_lean.master.Early38Price1
import order67_lean.master.Early38Price2
import order67_lean.master.FinalPure38w1362x12
import order67_lean.master.FinalPure38w1366x12
import order67_lean.master.FinalPure38w1370x12
import order67_lean.master.FinalPure38w1374x12
import order67_lean.master.FinalPure38w1378x12
import order67_lean.master.FinalPure38w1378x3
import order67_lean.master.FinalPure38w1378x5
import order67_lean.master.FinalPure38w1382x12
import order67_lean.master.FinalPure38w1382x3
import order67_lean.master.FinalPure38w1382x7
import order67_lean.master.FinalPure38w1386x12
import order67_lean.master.FinalPure38w1386x5
import order67_lean.master.FinalPure38w1390x12
import order67_lean.master.FinalPure38w1394x12
import order67_lean.master.Early39Price0
import order67_lean.master.Early39Price1
import order67_lean.master.Early39Price2
import order67_lean.master.FinalPure39w1364x10
import order67_lean.master.FinalPure39w1368x10
import order67_lean.master.FinalPure39w1372x10
import order67_lean.master.FinalPure39w1376x10
import order67_lean.master.FinalPure39w1376x2
import order67_lean.master.FinalPure39w1380x1
import order67_lean.master.FinalPure39w1380x10
import order67_lean.master.FinalPure39w1380x2
import order67_lean.master.FinalPure39w1380x3
import order67_lean.master.FinalPure39w1380x4
import order67_lean.master.FinalPure39w1380x5
import order67_lean.master.FinalPure39w1384x10
import order67_lean.master.FinalPure39w1384x3
import order67_lean.master.FinalPure39w1384x6
import order67_lean.master.FinalPure39w1388x10
import order67_lean.master.FinalPure39w1388x3
import order67_lean.master.FinalPure39w1392x10

/-! Both terminal pure cases are impossible. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices Sloped Conflict37
open scoped Classical
variable {G : Host}

theorem excludeWide (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 38 ∨ Reduction.highCount G = 39)
    (p : Exterior G) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (lo : 2*((Reduction.highCount G:Int)-25) ≤ exc (J G)) (hi : exc (J G) ≤ 52) : False := by
  by_cases big : 2*((Reduction.highCount G:Int)-24) ≤ exc (J G)
  · exact exclude l f stop done h p span big hi
  have v := feasible l f stop done (by omega) p span hi
  have t : Fine (supportSize G) (Reduction.highCount G) (exc (J G)) (Selection.width G) (B G) :=
    fine l f stop done (by omega) p span
  have := f.even
  have := p.size
  rcases h with h | h
  · rw [show supportSize G = 29 by omega,h,show exc (J G) = 26 by omega] at v t
    exact end38 v t
      Conflict.charge38_26_0_1742_80_13 Conflict.charge38_26_0_1360_12_0
      Conflict.charge38_26_1396_1742_12_0 Wide.charge38_26_1362_12_0
      Wide.charge38_26_1366_12_0 Wide.charge38_26_1370_12_0
      Wide.charge38_26_1374_12_0 Wide.charge38_26_1378_12_6
      Wide.charge38_26_1378_3_0 Wide.charge38_26_1378_5_4
      Wide.charge38_26_1382_12_8 Wide.charge38_26_1382_3_0
      Wide.charge38_26_1382_7_4 Wide.charge38_26_1386_12_6
      Wide.charge38_26_1386_5_0 Wide.charge38_26_1390_12_0
      Wide.charge38_26_1394_12_0
  · rw [show supportSize G = 28 by omega,h,show exc (J G) = 28 by omega] at v t
    exact end39 v t
      Conflict.charge39_28_0_1742_80_11 Conflict.charge39_28_0_1360_12_0
      Conflict.charge39_28_1396_1742_12_0 Wide.charge39_28_1364_10_0
      Wide.charge39_28_1368_10_0 Wide.charge39_28_1372_10_0
      Wide.charge39_28_1376_10_3 Wide.charge39_28_1376_2_0
      Wide.charge39_28_1380_1_0 Wide.charge39_28_1380_10_6
      Wide.charge39_28_1380_2_2 Wide.charge39_28_1380_3_3
      Wide.charge39_28_1380_4_4 Wide.charge39_28_1380_5_5
      Wide.charge39_28_1384_10_7 Wide.charge39_28_1384_3_0
      Wide.charge39_28_1384_6_4 Wide.charge39_28_1388_10_4
      Wide.charge39_28_1388_3_0 Wide.charge39_28_1392_10_0

end Erdos151.Order67.Master.Spend38
#print axioms Erdos151.Order67.Master.Spend38.excludeWide
