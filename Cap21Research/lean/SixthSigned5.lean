import SixthPlans
import SixthVector

namespace Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge20 : Charge := ⟨0,246287117,-244453526,223402497,0,0,0⟩

theorem signed20 : checkPre plan20 charge20 inputs := by decide +kernel

def charge21 : Charge := ⟨0,222304647,0,210116175,0,0,0⟩

theorem signed21 : checkPre plan21 charge21 inputs := by decide +kernel

def charge22 : Charge := ⟨0,308729725,-48461185,-328824416,0,0,68555876⟩

theorem signed22 : checkPre plan22 charge22 inputs := by decide +kernel

def charge23 : Charge := ⟨0,260741625,250294169,0,0,0,0⟩

theorem signed23 : checkPre plan23 charge23 inputs := by decide +kernel

#print axioms signed20
end Erdos151.Cap21.Limit.StepSix
