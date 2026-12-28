import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge4 : Charge := ⟨-232742125,0,251153751,-193778725,0,0,232742123⟩

theorem signed4 : checkPre plan4 charge4 inputs := by decide +kernel

def charge5 : Charge := ⟨0,-436686734,344781532,332228900,0,0,436686610⟩

theorem signed5 : checkPre plan5 charge5 inputs := by decide +kernel

def charge6 : Charge := ⟨0,356080286,0,291691792,0,0,0⟩

theorem signed6 : checkPre plan6 charge6 inputs := by decide +kernel

def charge7 : Charge := ⟨77678346,382018964,-847155295,0,0,0,387457985⟩

theorem signed7 : checkPre plan7 charge7 inputs := by decide +kernel

#print axioms signed4
end Erdos151.Cap21.Limit.StepSix
