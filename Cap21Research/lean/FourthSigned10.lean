import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge40 : Charge := ⟨0,1355452876,-329641005,-1087255610,0,0,61443739⟩

theorem signed40 : checkPre plan40 charge40 inputs := by decide +kernel

def charge41 : Charge := ⟨0,0,0,653257429,-500413990,0,0⟩

theorem signed41 : checkPre plan41 charge41 inputs := by decide +kernel

def charge42 : Charge := ⟨0,0,-659192757,515590441,0,0,659192724⟩

theorem signed42 : checkPre plan42 charge42 inputs := by decide +kernel

def charge43 : Charge := ⟨0,0,1468518500,680449603,-1800000000,0,0⟩

theorem signed43 : checkPre plan43 charge43 inputs := by decide +kernel

#print axioms signed40
end Erdos151.Cap21.Limit.StepFour
