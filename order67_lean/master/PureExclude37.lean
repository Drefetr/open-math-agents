import order67_lean.master.H37B26
import order67_lean.master.PlainRange37
import order67_lean.master.CnfApply37
import order67_lean.master.CnfPrice37Case0
import order67_lean.master.CnfPrice37Case1
import order67_lean.master.CnfPrice37Case2
import order67_lean.master.CnfPrice37Case3
import order67_lean.master.CnfPrice37Case4
import order67_lean.master.CnfPrice37Case5
import order67_lean.master.CnfPrice37Case6
import order67_lean.master.CnfPrice37Case7
import order67_lean.master.CnfPrice37Case8
import order67_lean.master.CnfPrice37Case9

/-! Only excess twenty-four remains on the pure side. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 LowerPrices Lower33 Sloped.Conflict Conflict37
variable {G : Host}

theorem pure24 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (lo : 24 ≤ exc (J G)) (hi : exc (J G) ≤ 52) (ub : debt G ≤ 57)
    :
    exc (J G) = 24 ∧ 1364 ≤ Selection.width G ∧ Selection.width G ≤ 1396 := by
  rcases pure_range37 a l f stop done h fl p lo hi ub with r|⟨eq,left,right⟩
  · exact r
  exact False.elim (apply_conflict37 a l f stop done h fl p eq ub (b26 a l f p stop done h fl eq) left right
    charge26_1370_15_0 charge26_1374_15_4 charge26_1374_3_0 charge26_1378_15_8
    charge26_1378_7_6 charge26_1378_5_0 charge26_1382_15_9 charge26_1382_8_0
    charge26_1386_15_0 charge26_1390_15_0)

end Erdos151.Order67.Master.Spend37
