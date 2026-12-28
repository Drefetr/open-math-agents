import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge136 : Charge := ⟨-1522981591,0,989369878,0,0,0,1522981579⟩

theorem signed136 : checkPre plan136 charge136 inputs := by decide +kernel

#print axioms signed136
end Erdos151.Cap21.Limit.StepFour
