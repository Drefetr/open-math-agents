import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge44 : Charge := ⟨0,0,0,0,863716154,0,0⟩

theorem signed44 : checkPre plan44 charge44 inputs := by decide +kernel

def charge45 : Charge := ⟨-1295677570,0,659558445,0,0,0,1295677479⟩

theorem signed45 : checkPre plan45 charge45 inputs := by decide +kernel

def charge46 : Charge := ⟨-1244546945,0,664143727,0,0,0,1244546908⟩

theorem signed46 : checkPre plan46 charge46 inputs := by decide +kernel

def charge47 : Charge := ⟨428595355,-638064206,388733209,-394547050,0,0,215282692⟩

theorem signed47 : checkPre plan47 charge47 inputs := by decide +kernel

#print axioms signed44
end Erdos151.Cap21.Limit.StepFour
