import SecondPlans
import SecondVector

namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge8 : Charge := ⟨4,229579957,0⟩

theorem signed8 : checkPre plan8 charge8 inputs := by decide +kernel

def charge9 : Charge := ⟨4,-385950913,385950913⟩

theorem signed9 : checkPre plan9 charge9 inputs := by decide +kernel

def charge10 : Charge := ⟨4,34952144,0⟩

theorem signed10 : checkPre plan10 charge10 inputs := by decide +kernel

#print axioms signed8
end Erdos151.Cap21.Limit.StepTwo
