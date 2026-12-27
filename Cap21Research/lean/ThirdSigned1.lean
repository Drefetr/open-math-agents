import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge4 : Charge := ⟨3,4,362440185,-759966011,0,397525826⟩

theorem signed4 : checkPre plan4 charge4 inputs := by decide +kernel

def charge5 : Charge := ⟨0,2,0,-798242864,0,798242864⟩

theorem signed5 : checkPre plan5 charge5 inputs := by decide +kernel

def charge6 : Charge := ⟨0,2,0,-601138593,0,601138593⟩

theorem signed6 : checkPre plan6 charge6 inputs := by decide +kernel

def charge7 : Charge := ⟨4,15,184254887,0,0,0⟩

theorem signed7 : checkPre plan7 charge7 inputs := by decide +kernel

#print axioms signed4
end Erdos151.Cap21.Limit.StepThree
