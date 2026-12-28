import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge124 : Charge := ⟨359786996,-101184509,328962642,250834964,0,0,0⟩

theorem signed124 : checkPre plan124 charge124 inputs := by decide +kernel

def charge125 : Charge := ⟨-622734888,301336452,290292706,0,0,0,622734865⟩

theorem signed125 : checkPre plan125 charge125 inputs := by decide +kernel

def charge126 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed126 : checkPre plan126 charge126 inputs := by decide +kernel

def charge127 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed127 : checkPre plan127 charge127 inputs := by decide +kernel

#print axioms signed124
end Erdos151.Cap21.Limit.StepFour
