import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge0 : Charge := ⟨566662434,-857228099,513568255,-442372462,0,0,290565656⟩

theorem signed0 : checkPre plan0 charge0 inputs := by decide +kernel

def charge1 : Charge := ⟨0,1297765146,-280844008,-997526701,0,0,0⟩

theorem signed1 : checkPre plan1 charge1 inputs := by decide +kernel

def charge2 : Charge := ⟨0,0,-645915375,505205479,0,0,645915366⟩

theorem signed2 : checkPre plan2 charge2 inputs := by decide +kernel

def charge3 : Charge := ⟨-358273777,239167096,-23185238,0,0,0,358273765⟩

theorem signed3 : checkPre plan3 charge3 inputs := by decide +kernel

#print axioms signed0
end Erdos151.Cap21.Limit.StepFour
