import GeneralHypothesisEquivalence67
import Order85Numerics.Certificates

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates
open Erdos151.Order67

/-- Conditional exclusion of at least 27 highs, with all sixteen numerical depths checked. -/
theorem reduced85_inactive_count_27 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (inactive : 27 ≤ (inactiveVertices G).card)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    : False := by
  have arithmetic : ∀ k, 16 ≤ k → k ≤ 31 → Nonempty (Coupled85Arithmetic k) := by
    intro k lo hi
    have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth16.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth17.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth18.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth19.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth20.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth21.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth22.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth23.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth24.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth25.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth26.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth27.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth28.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth29.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth30.certificate rfl⟩
    · exact ⟨coupled85Arithmetic_of_literal lo hi nine ten Order85Numerics.Depth31.certificate rfl⟩
  exact reduced85_inactive_count_27_of_arithmetic facts cap14 inactive stop done ret src nine ten
    (fun k lo hi => Classical.choice (arithmetic k lo hi))

/-- Conditional exclusion of at least 27 highs. -/
theorem reduced85_high_count_27 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 27 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    : False := by
  have := facts.top
  have := inactiveVertices_card G
  exact reduced85_inactive_count_27 facts cap14 (by omega) stop done ret src nine ten

end Erdos151.GeneralLower.PaidDeletion
