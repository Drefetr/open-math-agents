import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge8 : Charge := ⟨-1430575637,0,788257124,0,0,0,1430575637⟩

theorem signed8 : checkPre plan8 charge8 inputs := by decide +kernel

def charge9 : Charge := ⟨0,1800000000,0,0,0,0,0⟩

theorem signed9 : checkPre plan9 charge9 inputs := by decide +kernel

def charge10 : Charge := ⟨0,0,-796538463,0,0,0,796538463⟩

theorem signed10 : checkPre plan10 charge10 inputs := by decide +kernel

def charge11 : Charge := ⟨-1234621713,0,869249367,0,0,0,1234621688⟩

theorem signed11 : checkPre plan11 charge11 inputs := by decide +kernel

#print axioms signed8
end Erdos151.Cap21.Limit.StepFour
