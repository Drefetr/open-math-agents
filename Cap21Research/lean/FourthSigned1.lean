import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge4 : Charge := ⟨-496307357,281425225,-51013553,0,0,0,496307321⟩

theorem signed4 : checkPre plan4 charge4 inputs := by decide +kernel

def charge5 : Charge := ⟨0,0,-769745889,0,0,0,769745889⟩

theorem signed5 : checkPre plan5 charge5 inputs := by decide +kernel

def charge6 : Charge := ⟨684625588,-1204786456,608151139,0,0,0,520160833⟩

theorem signed6 : checkPre plan6 charge6 inputs := by decide +kernel

def charge7 : Charge := ⟨0,1552753904,0,0,0,0,0⟩

theorem signed7 : checkPre plan7 charge7 inputs := by decide +kernel

#print axioms signed4
end Erdos151.Cap21.Limit.StepFour
