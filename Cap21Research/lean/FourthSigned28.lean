import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge112 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed112 : checkPre plan112 charge112 inputs := by decide +kernel

def charge113 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed113 : checkPre plan113 charge113 inputs := by decide +kernel

def charge114 : Charge := ⟨0,0,0,0,0,0,0⟩

theorem signed114 : checkPre plan114 charge114 inputs := by decide +kernel

def charge115 : Charge := ⟨487898565,-929604516,72952460,416859478,393346076,0,441705951⟩

theorem signed115 : checkPre plan115 charge115 inputs := by decide +kernel

#print axioms signed112
end Erdos151.Cap21.Limit.StepFour
