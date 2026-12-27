import EightProfiles
import FringeRepair177

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support)

theorem swapMass177 :
    eightMass FirstLive177Hosts Swap177Entries = 2365 ∧
    (supportMass FirstLive177Hosts Swap177Entries).1 = 64 := by
  decide +kernel

theorem swap_rejects (b : Branch) (f : Support) (h t : ℕ) (sharp : Bool) :
    ¬ jointEight b f h t 177 64 FirstLive177Hosts Swap177Entries sharp := by
  rintro ⟨_,eq⟩
  rw [swapMass177.1] at eq
  omega

#print axioms swapMass177
#print axioms swap_rejects
end Erdos151.Cap21.Limit.LiveCell
