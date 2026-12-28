import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge24 : Charge := ⟨0,-455104218,267396899,255756233,0,0,455104081⟩

theorem signed24 : checkPre plan24 charge24 inputs := by decide +kernel

def charge25 : Charge := ⟨0,-439875218,262957096,249850632,0,0,439875201⟩

theorem signed25 : checkPre plan25 charge25 inputs := by decide +kernel

def charge26 : Charge := ⟨-276545245,-433747487,69153858,268942477,0,0,710292711⟩

theorem signed26 : checkPre plan26 charge26 inputs := by decide +kernel

def charge27 : Charge := ⟨0,0,-435000163,0,0,0,435000163⟩

theorem signed27 : checkPre plan27 charge27 inputs := by decide +kernel

#print axioms signed24
end Erdos151.Cap21.Limit.StepSix
