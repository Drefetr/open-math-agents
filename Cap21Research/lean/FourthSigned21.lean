import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge84 : Charge := ⟨-377097837,240016065,-60229140,0,0,0,377097722⟩

theorem signed84 : checkPre plan84 charge84 inputs := by decide +kernel

def charge85 : Charge := ⟨-394625624,226428899,-72289820,0,0,0,394625584⟩

theorem signed85 : checkPre plan85 charge85 inputs := by decide +kernel

def charge86 : Charge := ⟨0,-651527979,0,0,0,0,651527979⟩

theorem signed86 : checkPre plan86 charge86 inputs := by decide +kernel

def charge87 : Charge := ⟨224856766,0,140477851,0,0,0,0⟩

theorem signed87 : checkPre plan87 charge87 inputs := by decide +kernel

#print axioms signed84
end Erdos151.Cap21.Limit.StepFour
