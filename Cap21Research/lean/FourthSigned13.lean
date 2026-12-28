import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge52 : Charge := ⟨437994089,-755427160,396522579,-230554789,0,0,317433034⟩

theorem signed52 : checkPre plan52 charge52 inputs := by decide +kernel

def charge53 : Charge := ⟨485519345,-689194628,436639506,-186477340,0,0,203675267⟩

theorem signed53 : checkPre plan53 charge53 inputs := by decide +kernel

def charge54 : Charge := ⟨443780265,-320719872,405237631,-369281427,0,0,0⟩

theorem signed54 : checkPre plan54 charge54 inputs := by decide +kernel

def charge55 : Charge := ⟨0,1515578364,0,0,0,0,0⟩

theorem signed55 : checkPre plan55 charge55 inputs := by decide +kernel

#print axioms signed52
end Erdos151.Cap21.Limit.StepFour
