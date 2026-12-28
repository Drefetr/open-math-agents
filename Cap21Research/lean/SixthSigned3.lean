import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge12 : Charge := ⟨8500663,-1023127064,54801657,342525645,0,0,1014626363⟩

theorem signed12 : checkPre plan12 charge12 inputs := by decide +kernel

def charge13 : Charge := ⟨82084371,-861501398,229015269,335697153,0,0,779416983⟩

theorem signed13 : checkPre plan13 charge13 inputs := by decide +kernel

def charge14 : Charge := ⟨0,0,326953469,314518997,0,0,0⟩

theorem signed14 : checkPre plan14 charge14 inputs := by decide +kernel

def charge15 : Charge := ⟨-332237994,215053054,344867927,0,0,0,332237984⟩

theorem signed15 : checkPre plan15 charge15 inputs := by decide +kernel

#print axioms signed12
end Erdos151.Cap21.Limit.StepSix
