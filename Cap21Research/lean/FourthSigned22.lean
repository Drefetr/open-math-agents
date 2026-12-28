import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge88 : Charge := ⟨260110890,0,276035796,0,0,0,0⟩

theorem signed88 : checkPre plan88 charge88 inputs := by decide +kernel

def charge89 : Charge := ⟨-514070768,0,433437579,0,0,0,514070666⟩

theorem signed89 : checkPre plan89 charge89 inputs := by decide +kernel

def charge90 : Charge := ⟨-335914026,239404518,-27054203,0,0,0,335914015⟩

theorem signed90 : checkPre plan90 charge90 inputs := by decide +kernel

def charge91 : Charge := ⟨-354699619,274428425,82322441,0,0,0,354699599⟩

theorem signed91 : checkPre plan91 charge91 inputs := by decide +kernel

#print axioms signed88
end Erdos151.Cap21.Limit.StepFour
