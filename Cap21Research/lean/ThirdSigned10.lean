import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge40 : Charge := ⟨0,2,0,-770858327,0,770858327⟩

theorem signed40 : checkPre plan40 charge40 inputs := by decide +kernel

def charge41 : Charge := ⟨3,4,268310297,-781108909,0,512798612⟩

theorem signed41 : checkPre plan41 charge41 inputs := by decide +kernel

def charge42 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed42 : checkPre plan42 charge42 inputs := by decide +kernel

def charge43 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed43 : checkPre plan43 charge43 inputs := by decide +kernel

#print axioms signed40
end Erdos151.Cap21.Limit.StepThree
