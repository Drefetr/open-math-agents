import FourthPlans
import FourthVector

namespace Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

open Erdos151.Cap21.Replay

def charge100 : Charge := ⟨693242649,-956506515,626704918,-698424842,412912283,0,334983658⟩

theorem signed100 : checkPre plan100 charge100 inputs := by decide +kernel

def charge101 : Charge := ⟨-1446598892,433082241,415508229,0,0,0,1446598756⟩

theorem signed101 : checkPre plan101 charge101 inputs := by decide +kernel

def charge102 : Charge := ⟨711977812,-1272272970,-64756792,603209029,409158352,0,625051924⟩

theorem signed102 : checkPre plan102 charge102 inputs := by decide +kernel

def charge103 : Charge := ⟨497988852,471935473,453133321,434331168,223286893,0,0⟩

theorem signed103 : checkPre plan103 charge103 inputs := by decide +kernel

#print axioms signed100
end Erdos151.Cap21.Limit.StepFour
