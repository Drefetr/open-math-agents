import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge40 : Charge := ⟨286144418,-123035371,282427463,-333107350,0,0,0⟩

theorem signed40 : checkPre plan40 charge40 inputs := by decide +kernel

def charge41 : Charge := ⟨300133511,-210249223,292006496,-503464039,0,0,121573255⟩

theorem signed41 : checkPre plan41 charge41 inputs := by decide +kernel

def charge42 : Charge := ⟨-182436590,-515870759,233796851,223857680,0,0,698307349⟩

theorem signed42 : checkPre plan42 charge42 inputs := by decide +kernel

def charge43 : Charge := ⟨0,-65689952,0,-417384958,0,0,483074910⟩

theorem signed43 : checkPre plan43 charge43 inputs := by decide +kernel

#print axioms signed40
end Erdos151.Cap21.Limit.StepSix
