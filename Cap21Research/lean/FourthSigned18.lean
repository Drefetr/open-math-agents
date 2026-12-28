import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge72 : Charge := ⟨366373146,-566664650,331492349,-19963936,0,0,200291381⟩

theorem signed72 : checkPre plan72 charge72 inputs := by decide +kernel

def charge73 : Charge := ⟨367805255,-944787621,327963366,314946143,0,0,576982213⟩

theorem signed73 : checkPre plan73 charge73 inputs := by decide +kernel

def charge74 : Charge := ⟨0,779823866,0,0,0,0,0⟩

theorem signed74 : checkPre plan74 charge74 inputs := by decide +kernel

def charge75 : Charge := ⟨230609647,-255434556,209465733,0,0,0,24824835⟩

theorem signed75 : checkPre plan75 charge75 inputs := by decide +kernel

#print axioms signed72
end Erdos151.Cap21.Limit.StepFour
