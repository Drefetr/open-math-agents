import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge132 : Charge := ⟨-1495845609,0,869766388,0,0,-64201528,1495845609⟩

theorem signed132 : checkPre plan132 charge132 inputs := by decide +kernel

def charge133 : Charge := ⟨-1316836435,0,943955781,0,0,0,1316836409⟩

theorem signed133 : checkPre plan133 charge133 inputs := by decide +kernel

def charge134 : Charge := ⟨-434901358,0,1033296586,0,0,0,434901342⟩

theorem signed134 : checkPre plan134 charge134 inputs := by decide +kernel

def charge135 : Charge := ⟨-568435639,0,1087442684,0,0,0,568435639⟩

theorem signed135 : checkPre plan135 charge135 inputs := by decide +kernel

#print axioms signed132
end Erdos151.Cap21.Limit.StepFour
