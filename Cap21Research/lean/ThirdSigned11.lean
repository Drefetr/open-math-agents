import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge44 : Charge := ⟨0,15,0,0,0,0⟩

theorem signed44 : checkPre plan44 charge44 inputs := by decide +kernel

def charge45 : Charge := ⟨4,15,478880729,0,0,0⟩

theorem signed45 : checkPre plan45 charge45 inputs := by decide +kernel

def charge46 : Charge := ⟨2,3,304294573,-933932153,0,629637580⟩

theorem signed46 : checkPre plan46 charge46 inputs := by decide +kernel

def charge47 : Charge := ⟨3,4,274263248,-331961705,0,57698457⟩

theorem signed47 : checkPre plan47 charge47 inputs := by decide +kernel

#print axioms signed44
end Erdos151.Cap21.Limit.StepThree
