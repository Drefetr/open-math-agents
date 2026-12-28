import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge36 : Charge := ⟨-575481557,0,687407253,0,0,0,575481538⟩

theorem signed36 : checkPre plan36 charge36 inputs := by decide +kernel

def charge37 : Charge := ⟨408449971,-523905086,371536764,0,0,0,115455095⟩

theorem signed37 : checkPre plan37 charge37 inputs := by decide +kernel

def charge38 : Charge := ⟨0,0,-569817236,0,0,0,569817236⟩

theorem signed38 : checkPre plan38 charge38 inputs := by decide +kernel

def charge39 : Charge := ⟨616887470,-918380961,559512937,-565847885,0,0,307828439⟩

theorem signed39 : checkPre plan39 charge39 inputs := by decide +kernel

#print axioms signed36
end Erdos151.Cap21.Limit.StepFour
