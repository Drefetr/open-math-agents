import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge28 : Charge := ⟨0,0,1670493267,0,0,0,0⟩

theorem signed28 : checkPre plan28 charge28 inputs := by decide +kernel

def charge29 : Charge := ⟨-1089838752,0,668588799,0,0,0,1089838694⟩

theorem signed29 : checkPre plan29 charge29 inputs := by decide +kernel

def charge30 : Charge := ⟨468574453,-1007045446,421698006,0,0,0,538470942⟩

theorem signed30 : checkPre plan30 charge30 inputs := by decide +kernel

def charge31 : Charge := ⟨0,372309504,-450208649,0,0,0,77899145⟩

theorem signed31 : checkPre plan31 charge31 inputs := by decide +kernel

#print axioms signed28
end Erdos151.Cap21.Limit.StepFour
