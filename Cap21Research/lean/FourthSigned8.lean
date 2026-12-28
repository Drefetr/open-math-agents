import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge32 : Charge := ⟨0,194270707,-567109096,0,0,0,372838389⟩

theorem signed32 : checkPre plan32 charge32 inputs := by decide +kernel

def charge33 : Charge := ⟨0,-720737951,0,0,0,0,720737951⟩

theorem signed33 : checkPre plan33 charge33 inputs := by decide +kernel

def charge34 : Charge := ⟨-183890927,0,660931505,0,0,0,183890839⟩

theorem signed34 : checkPre plan34 charge34 inputs := by decide +kernel

def charge35 : Charge := ⟨-519639319,0,683516740,0,0,0,519639286⟩

theorem signed35 : checkPre plan35 charge35 inputs := by decide +kernel

#print axioms signed32
end Erdos151.Cap21.Limit.StepFour
