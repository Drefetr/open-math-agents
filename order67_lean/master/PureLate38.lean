import order67_lean.master.LateRange38
import order67_lean.master.Late38Price0
import order67_lean.master.Late38Price1
import order67_lean.master.Late38Price2
import order67_lean.master.Late38Price3
import order67_lean.master.Late38Price4
import order67_lean.master.Late38Price5
import order67_lean.master.Late38Price6
import order67_lean.master.Late38Price7
import order67_lean.master.Late38Price8
import order67_lean.master.Late38Price9
import order67_lean.master.Late38Price10
import order67_lean.master.Late38Price11
import order67_lean.master.Late38Price12
import order67_lean.master.Late38Price13
import order67_lean.master.Late39Price0
import order67_lean.master.Late39Price1
import order67_lean.master.Late39Price2
import order67_lean.master.Late39Price3
import order67_lean.master.Late39Price4
import order67_lean.master.Late39Price5
import order67_lean.master.Late39Price6
import order67_lean.master.Late39Price7
import order67_lean.master.Late39Price8
import order67_lean.master.Late39Price9
import order67_lean.master.Late39Price10
import order67_lean.master.Late39Price11
import order67_lean.master.Late39Price12


/-! Eliminate both possible pure exterior sizes. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices Sloped.Conflict Conflict37
variable {G : Host}

theorem exclude (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 38 ∨ Reduction.highCount G = 39)
    (p : Exterior G) (span : ∀ Q, Witness G Q → order Q = supportSize G)
    (lo : 2*((Reduction.highCount G:Int)-24) ≤ exc (J G)) (hi : exc (J G) ≤ 52) : False := by
  have v := feasible l f stop done (by omega) p span hi
  have := p.size
  rcases h with h | h
  · rw [show supportSize G = 29 by omega,h] at v
    exact prune38 v (by omega)
      charge38_28_0_1742_80_11 charge38_28_0_1366_10_0 charge38_28_1388_1742_10_0
      charge38_28_1368_1368_10_0 charge38_28_1372_1372_10_0 charge38_28_1376_1376_10_4
      charge38_28_1376_1376_3_0 charge38_28_1380_1380_10_7 charge38_28_1380_1380_6_5
      charge38_28_1380_1380_4_0 charge38_28_1384_1384_10_0 charge38_30_0_1376_10_0
      charge38_30_1378_1382_10_0 charge38_30_1382_1742_10_0
  · rw [show supportSize G = 28 by omega,h] at v
    exact prune39 v (by omega)
      charge39_30_0_1742_80_9 charge39_30_0_1368_8_0 charge39_30_1388_1742_8_0
      charge39_30_1370_1370_8_0 charge39_30_1374_1374_8_0 charge39_30_1378_1378_8_4
      charge39_30_1378_1378_3_0 charge39_30_1382_1382_8_5 charge39_30_1382_1382_4_0
      charge39_30_1386_1386_8_0 charge39_32_0_1376_8_0 charge39_32_1378_1382_8_0
      charge39_32_1382_1742_8_0

end Erdos151.Order67.Master.Spend38
#print axioms Erdos151.Order67.Master.Spend38.exclude
