import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge20 : Charge := ⟨-1241873375,0,664332707,0,0,0,1241873249⟩

theorem signed20 : checkPre plan20 charge20 inputs := by decide +kernel

def charge21 : Charge := ⟨-1054798087,0,610366928,0,0,0,1054798087⟩

theorem signed21 : checkPre plan21 charge21 inputs := by decide +kernel

def charge22 : Charge := ⟨0,531345681,-454676781,0,0,0,0⟩

theorem signed22 : checkPre plan22 charge22 inputs := by decide +kernel

def charge23 : Charge := ⟨-220625769,0,665331821,0,0,0,220625746⟩

theorem signed23 : checkPre plan23 charge23 inputs := by decide +kernel

#print axioms signed20
end Erdos151.Cap21.Limit.StepFour
