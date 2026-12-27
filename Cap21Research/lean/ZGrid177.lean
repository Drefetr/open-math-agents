import SpectrumGrid
import ZPrices

/-! Count branch/X pairs by the least Z compatible with the support flag.
    Each element of spectrumTable occurs only once by spectrumSize177. -/
namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck.Paired.Live
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem zGrid177 :
    (retainedBranches.filter fun t => t.1.high).length = 61 ∧
    (spectrumTable.filter fun t => ZCount.least t.1.1 == 0).length = 1100 ∧
    (spectrumTable.filter fun t => ZCount.least t.1.1 == 1).length = 1171 := by
  decide +kernel

#print axioms zGrid177
end Erdos151.Cap21.Paired
