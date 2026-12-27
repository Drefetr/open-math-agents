import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge24 : Charge := ⟨4,15,242664497,0,0,0⟩

theorem signed24 : checkPre plan24 charge24 inputs := by decide +kernel

def charge25 : Charge := ⟨4,15,248550434,0,0,-10⟩

theorem signed25 : checkPre plan25 charge25 inputs := by decide +kernel

def charge26 : Charge := ⟨4,15,275891357,0,0,0⟩

theorem signed26 : checkPre plan26 charge26 inputs := by decide +kernel

def charge27 : Charge := ⟨3,4,0,-174926128,0,174926128⟩

theorem signed27 : checkPre plan27 charge27 inputs := by decide +kernel

#print axioms signed24
end Erdos151.Cap21.Limit.StepThree
