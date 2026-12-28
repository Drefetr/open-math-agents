import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge56 : Charge := ⟨577753244,-567321121,524441775,0,0,0,0⟩

theorem signed56 : checkPre plan56 charge56 inputs := by decide +kernel

def charge57 : Charge := ⟨-1338182773,0,922268311,0,0,0,1338182748⟩

theorem signed57 : checkPre plan57 charge57 inputs := by decide +kernel

def charge58 : Charge := ⟨0,0,-662003437,0,0,0,662003437⟩

theorem signed58 : checkPre plan58 charge58 inputs := by decide +kernel

def charge59 : Charge := ⟨0,0,0,401950279,-163250096,0,0⟩

theorem signed59 : checkPre plan59 charge59 inputs := by decide +kernel

#print axioms signed56
end Erdos151.Cap21.Limit.StepFour
