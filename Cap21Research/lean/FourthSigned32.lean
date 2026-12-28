import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge128 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed128 : checkPre plan128 charge128 inputs := by decide +kernel

def charge129 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed129 : checkPre plan129 charge129 inputs := by decide +kernel

def charge130 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed130 : checkPre plan130 charge130 inputs := by decide +kernel

def charge131 : Charge := ⟨-813622151,0,1070764854,0,0,40306074,813622141⟩

theorem signed131 : checkPre plan131 charge131 inputs := by decide +kernel

#print axioms signed128
end Erdos151.Cap21.Limit.StepFour
