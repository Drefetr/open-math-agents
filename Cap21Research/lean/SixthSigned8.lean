import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge32 : Charge := ⟨0,-620686353,267408228,255922034,0,0,620686316⟩

theorem signed32 : checkPre plan32 charge32 inputs := by decide +kernel

def charge33 : Charge := ⟨301562919,-178443729,296329034,-471289732,0,0,51841508⟩

theorem signed33 : checkPre plan33 charge33 inputs := by decide +kernel

def charge34 : Charge := ⟨311595848,-146611753,298339942,-585825764,0,0,122501727⟩

theorem signed34 : checkPre plan34 charge34 inputs := by decide +kernel

def charge35 : Charge := ⟨11349686,0,-663459262,0,0,0,652109576⟩

theorem signed35 : checkPre plan35 charge35 inputs := by decide +kernel

#print axioms signed32
end Erdos151.Cap21.Limit.StepSix
