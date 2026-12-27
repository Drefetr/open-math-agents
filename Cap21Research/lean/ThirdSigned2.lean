import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge8 : Charge := ⟨2,3,335004058,-605635063,0,270631005⟩

theorem signed8 : checkPre plan8 charge8 inputs := by decide +kernel

def charge9 : Charge := ⟨3,4,636547229,-314265216,0,0⟩

theorem signed9 : checkPre plan9 charge9 inputs := by decide +kernel

def charge10 : Charge := ⟨4,15,292999058,0,0,0⟩

theorem signed10 : checkPre plan10 charge10 inputs := by decide +kernel

def charge11 : Charge := ⟨3,4,330941781,-400185466,0,69243685⟩

theorem signed11 : checkPre plan11 charge11 inputs := by decide +kernel

#print axioms signed8
end Erdos151.Cap21.Limit.StepThree
