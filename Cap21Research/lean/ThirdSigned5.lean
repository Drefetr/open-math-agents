import ThirdPlans
import ThirdVector

namespace Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge20 : Charge := ⟨2,3,334279021,-639210103,0,304931082⟩

theorem signed20 : checkPre plan20 charge20 inputs := by decide +kernel

def charge21 : Charge := ⟨4,15,263193670,0,0,0⟩

theorem signed21 : checkPre plan21 charge21 inputs := by decide +kernel

def charge22 : Charge := ⟨4,15,355967850,0,0,0⟩

theorem signed22 : checkPre plan22 charge22 inputs := by decide +kernel

def charge23 : Charge := ⟨3,4,0,-588447499,0,588447499⟩

theorem signed23 : checkPre plan23 charge23 inputs := by decide +kernel

#print axioms signed20
end Erdos151.Cap21.Limit.StepThree
