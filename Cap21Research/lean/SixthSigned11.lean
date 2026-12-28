import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge44 : Charge := ⟨0,274148926,0,0,0,0,0⟩

theorem signed44 : checkPre plan44 charge44 inputs := by decide +kernel

def charge45 : Charge := ⟨-351584328,311920613,0,0,0,0,351584328⟩

theorem signed45 : checkPre plan45 charge45 inputs := by decide +kernel

def charge46 : Charge := ⟨0,-213258513,318074113,-484650183,0,0,379834583⟩

theorem signed46 : checkPre plan46 charge46 inputs := by decide +kernel

def charge47 : Charge := ⟨0,-340158521,0,565675022,0,0,340158363⟩

theorem signed47 : checkPre plan47 charge47 inputs := by decide +kernel

#print axioms signed44
end Erdos151.Cap21.Limit.StepSix
