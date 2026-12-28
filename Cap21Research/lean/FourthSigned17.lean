import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge68 : Charge := ⟨0,804833869,-158794688,-656872662,0,0,10833481⟩

theorem signed68 : checkPre plan68 charge68 inputs := by decide +kernel

def charge69 : Charge := ⟨300368775,-480909327,271650087,-5800079,0,0,180540528⟩

theorem signed69 : checkPre plan69 charge69 inputs := by decide +kernel

def charge70 : Charge := ⟨-414161165,293530123,-123355764,0,0,0,414161111⟩

theorem signed70 : checkPre plan70 charge70 inputs := by decide +kernel

def charge71 : Charge := ⟨0,0,927457743,-972691601,0,0,45233858⟩

theorem signed71 : checkPre plan71 charge71 inputs := by decide +kernel

#print axioms signed68
end Erdos151.Cap21.Limit.StepFour
