import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge12 : Charge := ⟨-1341967294,0,1001983106,0,0,0,1341967290⟩

theorem signed12 : checkPre plan12 charge12 inputs := by decide +kernel

def charge13 : Charge := ⟨694400756,-670086424,619499324,0,0,0,0⟩

theorem signed13 : checkPre plan13 charge13 inputs := by decide +kernel

def charge14 : Charge := ⟨530326007,-172981471,483122545,0,0,0,0⟩

theorem signed14 : checkPre plan14 charge14 inputs := by decide +kernel

def charge15 : Charge := ⟨0,0,-758257977,0,0,0,758257977⟩

theorem signed15 : checkPre plan15 charge15 inputs := by decide +kernel

#print axioms signed12
end Erdos151.Cap21.Limit.StepFour
