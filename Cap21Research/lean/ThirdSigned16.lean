import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge64 : Charge := ⟨4,15,657145410,0,0,0⟩

theorem signed64 : checkPre plan64 charge64 inputs := by decide +kernel

#print axioms signed64
end Erdos151.Cap21.Limit.StepThree
