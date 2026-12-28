import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge28 : Charge := ⟨0,227663063,-160069446,207112721,0,0,0⟩

theorem signed28 : checkPre plan28 charge28 inputs := by decide +kernel

def charge29 : Charge := ⟨0,306635640,-142737595,-283153079,0,0,119255034⟩

theorem signed29 : checkPre plan29 charge29 inputs := by decide +kernel

def charge30 : Charge := ⟨0,303207135,291679832,0,0,0,0⟩

theorem signed30 : checkPre plan30 charge30 inputs := by decide +kernel

def charge31 : Charge := ⟨0,-186215679,253689821,242374676,0,0,186215660⟩

theorem signed31 : checkPre plan31 charge31 inputs := by decide +kernel

#print axioms signed28
end Erdos151.Cap21.Limit.StepSix
