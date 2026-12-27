import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge56 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed56 : checkPre plan56 charge56 inputs := by decide +kernel

def charge57 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed57 : checkPre plan57 charge57 inputs := by decide +kernel

def charge58 : Charge := ⟨3,4,47714511,-102259284,0,54544773⟩

theorem signed58 : checkPre plan58 charge58 inputs := by decide +kernel

def charge59 : Charge := ⟨3,4,63943487,0,0,0⟩

theorem signed59 : checkPre plan59 charge59 inputs := by decide +kernel

#print axioms signed56
end Erdos151.Cap21.Limit.StepThree
