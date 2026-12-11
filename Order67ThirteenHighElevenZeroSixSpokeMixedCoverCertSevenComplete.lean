import Order67ThirteenHighElevenZeroSixSpokeMixedCoverCertSeven
import Mathlib

set_option maxRecDepth 10000

namespace Erdos151.Order67

theorem mixedSevenCapProfiles_complete (d : Fin 6 → Fin 3)
    (h : (∑ a, (d a).val) ≤ 2) : d ∈ mixedSevenCapProfiles := by
  decide +revert

theorem mixedSevenCheck_all (i : Fin 38) (d : Fin 6 → Fin 3) (j : Fin 3) :
    checkMixedCoverSeven i d j := by
  by_cases hProfileBound : (∑ a, (d a).val) ≤ 2
  · exact mixedSevenCheck_of_profile i d (mixedSevenCapProfiles_complete d hProfileBound) j
  · dsimp [checkMixedCoverSeven]
    intro hTotal _ _
    have hsum : (∑ a, (2 + (d a).val)) = 12 + ∑ a, (d a).val := by
      simp [Finset.sum_add_distrib]
    omega

end Erdos151.Order67
