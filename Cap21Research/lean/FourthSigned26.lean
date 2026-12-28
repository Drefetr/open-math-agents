import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge104 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed104 : checkPre plan104 charge104 inputs := by decide +kernel

def charge105 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed105 : checkPre plan105 charge105 inputs := by decide +kernel

def charge106 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed106 : checkPre plan106 charge106 inputs := by decide +kernel

def charge107 : Charge := ⟨716982925,-1029014613,644446013,0,0,0,312031647⟩

theorem signed107 : checkPre plan107 charge107 inputs := by decide +kernel

#print axioms signed104
end Erdos151.Cap21.Limit.StepFour
