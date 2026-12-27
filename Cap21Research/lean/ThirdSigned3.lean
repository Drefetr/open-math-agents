import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge12 : Charge := ⟨4,15,648559625,0,0,0⟩

theorem signed12 : checkPre plan12 charge12 inputs := by decide +kernel

def charge13 : Charge := ⟨3,4,522795965,-353751890,0,0⟩

theorem signed13 : checkPre plan13 charge13 inputs := by decide +kernel

def charge14 : Charge := ⟨2,3,337471438,-671176002,0,333704564⟩

theorem signed14 : checkPre plan14 charge14 inputs := by decide +kernel

def charge15 : Charge := ⟨4,15,455845600,0,0,0⟩

theorem signed15 : checkPre plan15 charge15 inputs := by decide +kernel

#print axioms signed12
end Erdos151.Cap21.Limit.StepThree
