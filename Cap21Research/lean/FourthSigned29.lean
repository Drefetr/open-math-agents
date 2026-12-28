import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge116 : Charge := ⟨480949410,465528117,-500336193,-356877400,394931007,0,-3⟩

theorem signed116 : checkPre plan116 charge116 inputs := by decide +kernel

def charge117 : Charge := ⟨400853048,-534593744,362865334,-294473929,0,0,133740658⟩

theorem signed117 : checkPre plan117 charge117 inputs := by decide +kernel

def charge118 : Charge := ⟨-1229235405,369541316,354043951,337874776,0,0,1229235264⟩

theorem signed118 : checkPre plan118 charge118 inputs := by decide +kernel

def charge119 : Charge := ⟨0,1083361150,559938098,0,0,0,-26⟩

theorem signed119 : checkPre plan119 charge119 inputs := by decide +kernel

#print axioms signed116
end Erdos151.Cap21.Limit.StepFour
