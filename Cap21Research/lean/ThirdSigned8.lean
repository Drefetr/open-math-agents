import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge32 : Charge := ⟨4,15,216600036,0,0,0⟩

theorem signed32 : checkPre plan32 charge32 inputs := by decide +kernel

def charge33 : Charge := ⟨4,15,213598461,0,0,0⟩

theorem signed33 : checkPre plan33 charge33 inputs := by decide +kernel

def charge34 : Charge := ⟨3,4,120610226,0,0,0⟩

theorem signed34 : checkPre plan34 charge34 inputs := by decide +kernel

def charge35 : Charge := ⟨0,2,0,-881360877,355654030,881360832⟩

theorem signed35 : checkPre plan35 charge35 inputs := by decide +kernel

#print axioms signed32
end Erdos151.Cap21.Limit.StepThree
