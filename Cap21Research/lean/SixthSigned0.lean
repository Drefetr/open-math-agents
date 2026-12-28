import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge0 : Charge := ⟨241217630,361063863,-898227520,0,0,0,295946027⟩

theorem signed0 : checkPre plan0 charge0 inputs := by decide +kernel

def charge1 : Charge := ⟨-297621888,330234274,336714624,0,0,0,297621888⟩

theorem signed1 : checkPre plan1 charge1 inputs := by decide +kernel

def charge2 : Charge := ⟨285078302,191634792,364094675,-732286584,0,0,-2⟩

theorem signed2 : checkPre plan2 charge2 inputs := by decide +kernel

def charge3 : Charge := ⟨0,-122957172,337389159,322108164,0,0,122957166⟩

theorem signed3 : checkPre plan3 charge3 inputs := by decide +kernel

#print axioms signed0
end Erdos151.Cap21.Limit.StepSix
