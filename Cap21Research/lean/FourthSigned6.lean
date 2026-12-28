import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge24 : Charge := ⟨355152281,0,324630548,0,0,0,0⟩

theorem signed24 : checkPre plan24 charge24 inputs := by decide +kernel

def charge25 : Charge := ⟨-1115196057,0,584711862,0,0,0,1115196057⟩

theorem signed25 : checkPre plan25 charge25 inputs := by decide +kernel

def charge26 : Charge := ⟨-1155204061,0,573534335,0,0,0,1155204061⟩

theorem signed26 : checkPre plan26 charge26 inputs := by decide +kernel

def charge27 : Charge := ⟨0,1142651649,-663143642,0,0,0,0⟩

theorem signed27 : checkPre plan27 charge27 inputs := by decide +kernel

#print axioms signed24
end Erdos151.Cap21.Limit.StepFour
