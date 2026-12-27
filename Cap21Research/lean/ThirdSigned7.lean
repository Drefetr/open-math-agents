import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge28 : Charge := ⟨2,3,149402682,-789887265,0,640484583⟩

theorem signed28 : checkPre plan28 charge28 inputs := by decide +kernel

def charge29 : Charge := ⟨3,4,53166835,-179291649,0,126124814⟩

theorem signed29 : checkPre plan29 charge29 inputs := by decide +kernel

def charge30 : Charge := ⟨3,4,0,-150569028,0,150569028⟩

theorem signed30 : checkPre plan30 charge30 inputs := by decide +kernel

def charge31 : Charge := ⟨0,2,0,-517765740,0,517765740⟩

theorem signed31 : checkPre plan31 charge31 inputs := by decide +kernel

#print axioms signed28
end Erdos151.Cap21.Limit.StepThree
