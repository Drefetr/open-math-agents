import SecondPlans
import SecondVector

namespace Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge4 : Charge := ⟨5,0,0⟩

theorem signed4 : checkPre plan4 charge4 inputs := by decide +kernel

def charge5 : Charge := ⟨5,0,0⟩

theorem signed5 : checkPre plan5 charge5 inputs := by decide +kernel

def charge6 : Charge := ⟨5,-122270003,122270003⟩

theorem signed6 : checkPre plan6 charge6 inputs := by decide +kernel

def charge7 : Charge := ⟨5,286938107,0⟩

theorem signed7 : checkPre plan7 charge7 inputs := by decide +kernel

#print axioms signed4
end Erdos151.Cap21.Limit.StepTwo
