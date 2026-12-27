import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge52 : Charge := ⟨2,3,285309746,-469580752,0,184271006⟩

theorem signed52 : checkPre plan52 charge52 inputs := by decide +kernel

def charge53 : Charge := ⟨3,4,529425625,-334406968,0,0⟩

theorem signed53 : checkPre plan53 charge53 inputs := by decide +kernel

def charge54 : Charge := ⟨3,4,402386424,-292391050,0,0⟩

theorem signed54 : checkPre plan54 charge54 inputs := by decide +kernel

def charge55 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed55 : checkPre plan55 charge55 inputs := by decide +kernel

#print axioms signed52
end Erdos151.Cap21.Limit.StepThree
