import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge80 : Charge := ⟨343771623,-250537637,314415437,-96850638,0,0,0⟩

theorem signed80 : checkPre plan80 charge80 inputs := by decide +kernel

def charge81 : Charge := ⟨-641401240,0,542068935,0,0,0,641401197⟩

theorem signed81 : checkPre plan81 charge81 inputs := by decide +kernel

def charge82 : Charge := ⟨-404114091,287294227,-24770445,0,0,0,404114070⟩

theorem signed82 : checkPre plan82 charge82 inputs := by decide +kernel

def charge83 : Charge := ⟨-294047411,282859962,-141709677,0,0,0,294047367⟩

theorem signed83 : checkPre plan83 charge83 inputs := by decide +kernel

#print axioms signed80
end Erdos151.Cap21.Limit.StepFour
