import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge16 : Charge := ⟨2,3,342818959,-816579231,0,473760272⟩

theorem signed16 : checkPre plan16 charge16 inputs := by decide +kernel

def charge17 : Charge := ⟨4,15,572478261,0,0,-15⟩

theorem signed17 : checkPre plan17 charge17 inputs := by decide +kernel

def charge18 : Charge := ⟨3,4,599452997,-372999389,0,0⟩

theorem signed18 : checkPre plan18 charge18 inputs := by decide +kernel

def charge19 : Charge := ⟨3,4,630553780,-323415187,0,0⟩

theorem signed19 : checkPre plan19 charge19 inputs := by decide +kernel

#print axioms signed16
end Erdos151.Cap21.Limit.StepThree
