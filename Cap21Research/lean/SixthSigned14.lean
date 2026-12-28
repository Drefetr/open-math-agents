import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge56 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed56 : checkPre plan56 charge56 inputs := by decide +kernel

#print axioms signed56
end Erdos151.Cap21.Limit.StepSix
