import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge120 : Charge := ⟨326704388,219374657,302248850,283861561,0,0,0⟩

theorem signed120 : checkPre plan120 charge120 inputs := by decide +kernel

def charge121 : Charge := ⟨-306935485,317001385,-521739766,0,0,0,511673866⟩

theorem signed121 : checkPre plan121 charge121 inputs := by decide +kernel

def charge122 : Charge := ⟨383991898,368775881,-650181717,326314633,0,0,0⟩

theorem signed122 : checkPre plan122 charge122 inputs := by decide +kernel

def charge123 : Charge := ⟨342323353,-1072425993,19973489,0,0,0,730102638⟩

theorem signed123 : checkPre plan123 charge123 inputs := by decide +kernel

#print axioms signed120
end Erdos151.Cap21.Limit.StepFour
