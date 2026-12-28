import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge108 : Charge := ⟨-1213004169,367245167,578786214,0,0,0,1213004159⟩

theorem signed108 : checkPre plan108 charge108 inputs := by decide +kernel

def charge109 : Charge := ⟨-850879196,374239395,521295845,0,0,0,850879196⟩

theorem signed109 : checkPre plan109 charge109 inputs := by decide +kernel

def charge110 : Charge := ⟨544921481,523190967,-1131131107,0,0,0,63018659⟩

theorem signed110 : checkPre plan110 charge110 inputs := by decide +kernel

def charge111 : Charge := ⟨-366194831,459275528,-804405374,0,0,0,711324677⟩

theorem signed111 : checkPre plan111 charge111 inputs := by decide +kernel

#print axioms signed108
end Erdos151.Cap21.Limit.StepFour
