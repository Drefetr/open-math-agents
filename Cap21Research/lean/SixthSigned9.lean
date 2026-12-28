import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge36 : Charge := ⟨0,254386424,-27532592,230799676,0,0,0⟩

theorem signed36 : checkPre plan36 charge36 inputs := by decide +kernel

def charge37 : Charge := ⟨324052576,313273708,-1517885,-617455318,0,0,0⟩

theorem signed37 : checkPre plan37 charge37 inputs := by decide +kernel

def charge38 : Charge := ⟨-293075620,-348775185,107233913,269792817,0,0,641850692⟩

theorem signed38 : checkPre plan38 charge38 inputs := by decide +kernel

def charge39 : Charge := ⟨-93705119,235591942,0,0,0,0,93704937⟩

theorem signed39 : checkPre plan39 charge39 inputs := by decide +kernel

#print axioms signed36
end Erdos151.Cap21.Limit.StepSix
