import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge48 : Charge := ⟨573997685,-861785118,520660465,-569099117,0,0,336226085⟩

theorem signed48 : checkPre plan48 charge48 inputs := by decide +kernel

def charge49 : Charge := ⟨0,0,1800000000,-1707976136,0,0,0⟩

theorem signed49 : checkPre plan49 charge49 inputs := by decide +kernel

def charge50 : Charge := ⟨0,856102053,-196473097,-829375477,0,0,169746521⟩

theorem signed50 : checkPre plan50 charge50 inputs := by decide +kernel

def charge51 : Charge := ⟨0,0,0,432496586,-178209622,0,0⟩

theorem signed51 : checkPre plan51 charge51 inputs := by decide +kernel

#print axioms signed48
end Erdos151.Cap21.Limit.StepFour
