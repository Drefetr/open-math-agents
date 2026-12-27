import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge0 : Charge := ⟨4,15,124992746,0,0,0⟩

theorem signed0 : checkPre plan0 charge0 inputs := by decide +kernel

def charge1 : Charge := ⟨2,3,468205880,-1344400461,0,876194581⟩

theorem signed1 : checkPre plan1 charge1 inputs := by decide +kernel

def charge2 : Charge := ⟨4,15,563384785,0,0,0⟩

theorem signed2 : checkPre plan2 charge2 inputs := by decide +kernel

def charge3 : Charge := ⟨4,15,609279484,0,0,0⟩

theorem signed3 : checkPre plan3 charge3 inputs := by decide +kernel

#print axioms signed0
end Erdos151.Cap21.Limit.StepThree
