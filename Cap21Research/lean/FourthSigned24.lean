import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge96 : Charge := ⟨278947824,461293919,-386935528,409208967,0,0,0⟩

theorem signed96 : checkPre plan96 charge96 inputs := by decide +kernel

def charge97 : Charge := ⟨-1626976491,492693407,510041473,0,0,0,1626976491⟩

theorem signed97 : checkPre plan97 charge97 inputs := by decide +kernel

def charge98 : Charge := ⟨0,1144700950,-315289492,626027994,387782061,0,0⟩

theorem signed98 : checkPre plan98 charge98 inputs := by decide +kernel

def charge99 : Charge := ⟨561472372,701715995,676934043,627967736,-1108191127,0,0⟩

theorem signed99 : checkPre plan99 charge99 inputs := by decide +kernel

#print axioms signed96
end Erdos151.Cap21.Limit.StepFour
