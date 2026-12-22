import order67_lean.master.MixedExclude
import order67_lean.master.LowExclude
import order67_lean.master.FiveChecks
import order67_lean.master.FiveExclude

/-! With at most seven crossing marks the mixed vertex is either
the sole inactive low or a high. Both alternatives are impossible. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem cut_zero34 (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (e : exc (J G) ≤ 24) (few : crossing G ≤ 7) : crossing G = 0 := by
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,one,sz⟩
  · exact zero.1
  exfalso
  have top := f.top
  by_cases short : supportSize G = 32
  · by_cases d : 24 ≤ debt G
    · exact exclude_low32 f l a.paths stop done h short e d few
    have := f.bottom
    have := crossing_identity f.free
    have := full_le_debt f.free f.cap
    exact exclude_cut_five32 f l a.paths stop done h (by omega) (by omega) (by omega) short
  exact exclude_mixed_active f l a.paths stop done h (by omega) e five few one FivePrices.prices

end Erdos151.Order67.Master
