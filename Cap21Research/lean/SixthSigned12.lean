import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge48 : Charge := ⟨0,0,-633763983,0,0,0,633763983⟩

theorem signed48 : checkPre plan48 charge48 inputs := by decide +kernel

def charge49 : Charge := ⟨220166343,322952764,312626088,-691934430,0,0,0⟩

theorem signed49 : checkPre plan49 charge49 inputs := by decide +kernel

def charge50 : Charge := ⟨167016355,239125739,0,0,0,0,-10⟩

theorem signed50 : checkPre plan50 charge50 inputs := by decide +kernel

def charge51 : Charge := ⟨140462813,331159770,-821067202,0,0,0,349444619⟩

theorem signed51 : checkPre plan51 charge51 inputs := by decide +kernel

#print axioms signed48
end Erdos151.Cap21.Limit.StepSix
