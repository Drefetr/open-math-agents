import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge92 : Charge := ⟨-465955930,283427762,-56430644,0,0,0,465955921⟩

theorem signed92 : checkPre plan92 charge92 inputs := by decide +kernel

def charge93 : Charge := ⟨277676923,0,-73464389,0,0,0,-2⟩

theorem signed93 : checkPre plan93 charge93 inputs := by decide +kernel

def charge94 : Charge := ⟨-520696379,0,517158312,0,0,0,520696379⟩

theorem signed94 : checkPre plan94 charge94 inputs := by decide +kernel

def charge95 : Charge := ⟨0,550840316,531400391,481522182,462082257,0,0⟩

theorem signed95 : checkPre plan95 charge95 inputs := by decide +kernel

#print axioms signed92
end Erdos151.Cap21.Limit.StepFour
