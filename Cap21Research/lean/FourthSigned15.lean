import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge60 : Charge := ⟨-984544387,0,485190288,0,0,0,984544248⟩

theorem signed60 : checkPre plan60 charge60 inputs := by decide +kernel

def charge61 : Charge := ⟨-526500171,0,533766599,0,0,0,526500042⟩

theorem signed61 : checkPre plan61 charge61 inputs := by decide +kernel

def charge62 : Charge := ⟨-424469498,295845264,-262927409,0,0,0,424469404⟩

theorem signed62 : checkPre plan62 charge62 inputs := by decide +kernel

def charge63 : Charge := ⟨0,0,0,350191498,336167156,0,0⟩

theorem signed63 : checkPre plan63 charge63 inputs := by decide +kernel

#print axioms signed60
end Erdos151.Cap21.Limit.StepFour
