import FirstProfiles
import ForkSmall177

/-! The only maximal-score deletion state in either small profile
    has numerator one. Test every candidate, not just this state. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

def smallRoot : CutRow := ⟨14,7,2,14,true⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem firstMass177 :
    firstMass Fringe177Hosts smallRoot = 1 ∧ firstMass BareFork177Hosts smallRoot = 1 ∧
    firstTest 1 Fringe177Hosts = true ∧ firstTest 1 BareFork177Hosts = true ∧
    firstTest 16 Fringe177Hosts = false ∧ firstTest 64 BareFork177Hosts = false := by
  decide +kernel

theorem firstRejects177 (b : Branch) (f : Support) (sharp : Bool) :
    ¬ jointFirst b f 177 16 Fringe177Hosts Fringe177Entries sharp ∧
    ¬ jointFirst b f 177 64 BareFork177Hosts BareFork177Entries sharp := by
  obtain ⟨_,_,_,_,h,k⟩ := firstMass177
  exact ⟨fun a => Bool.false_ne_true (h.symm.trans a.2),
         fun a => Bool.false_ne_true (k.symm.trans a.2)⟩

#print axioms firstMass177
#print axioms firstRejects177
end Erdos151.Cap21.Limit.LiveCell
