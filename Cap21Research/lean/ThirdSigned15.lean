import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge60 : Charge := ⟨4,15,75419917,0,0,0⟩

theorem signed60 : checkPre plan60 charge60 inputs := by decide +kernel

def charge61 : Charge := ⟨4,15,2921733,0,0,0⟩

theorem signed61 : checkPre plan61 charge61 inputs := by decide +kernel

def charge62 : Charge := ⟨4,15,707426685,0,0,0⟩

theorem signed62 : checkPre plan62 charge62 inputs := by decide +kernel

def charge63 : Charge := ⟨4,15,443981742,0,0,0⟩

theorem signed63 : checkPre plan63 charge63 inputs := by decide +kernel

#print axioms signed60
end Erdos151.Cap21.Limit.StepThree
