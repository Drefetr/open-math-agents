import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge36 : Charge := ⟨0,2,0,-709637328,444772165,709637197⟩

theorem signed36 : checkPre plan36 charge36 inputs := by decide +kernel

def charge37 : Charge := ⟨0,2,0,-282806643,-441225965,724032608⟩

theorem signed37 : checkPre plan37 charge37 inputs := by decide +kernel

def charge38 : Charge := ⟨0,2,0,-829994577,456373316,829994441⟩

theorem signed38 : checkPre plan38 charge38 inputs := by decide +kernel

def charge39 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed39 : checkPre plan39 charge39 inputs := by decide +kernel

#print axioms signed36
end Erdos151.Cap21.Limit.StepThree
