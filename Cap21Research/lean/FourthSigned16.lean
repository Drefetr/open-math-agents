import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge64 : Charge := ⟨-1194531945,0,588673610,0,0,0,1194531827⟩

theorem signed64 : checkPre plan64 charge64 inputs := by decide +kernel

def charge65 : Charge := ⟨0,0,0,260702115,0,0,0⟩

theorem signed65 : checkPre plan65 charge65 inputs := by decide +kernel

def charge66 : Charge := ⟨299346522,-297117907,271531704,0,0,0,0⟩

theorem signed66 : checkPre plan66 charge66 inputs := by decide +kernel

def charge67 : Charge := ⟨305939145,-462814571,277273776,-238835406,0,0,156875364⟩

theorem signed67 : checkPre plan67 charge67 inputs := by decide +kernel

#print axioms signed64
end Erdos151.Cap21.Limit.StepFour
