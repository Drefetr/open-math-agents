import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge8 : Charge := ⟨218842639,358031480,345710186,-401752162,0,0,0⟩

theorem signed8 : checkPre plan8 charge8 inputs := by decide +kernel

def charge9 : Charge := ⟨73684393,166708106,0,624734455,0,0,0⟩

theorem signed9 : checkPre plan9 charge9 inputs := by decide +kernel

def charge10 : Charge := ⟨85256488,375124442,-794576389,0,0,0,334195459⟩

theorem signed10 : checkPre plan10 charge10 inputs := by decide +kernel

def charge11 : Charge := ⟨230540122,216072323,357341083,-608908933,0,0,0⟩

theorem signed11 : checkPre plan11 charge11 inputs := by decide +kernel

#print axioms signed8
end Erdos151.Cap21.Limit.StepSix
