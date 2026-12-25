import GeneralHypothesisEquivalence67
import Order85High24Numerics.Certificates

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates
open Erdos151.Order67

/-- Conditional exclusion of at least 24 inactive vertices at order 85. -/
theorem reduced85_inactive_count_24 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 24 ≤ (inactiveVertices G).card)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  apply High24.exclude_inactive facts cap14 high stop done ret src nine ten
  intro k lo hi
  have cases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, Order85Numerics.High24.Depth16.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth17.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth18.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth19.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth20.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth21.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth22.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth23.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth24.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth25.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth26.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth27.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth28.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth29.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth30.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth31.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, Order85Numerics.High24.Depth32.certificate, (by decide +kernel), (by decide +kernel)⟩⟩

/-- Conditional exclusion of at least 24 high vertices at order 85. -/
theorem reduced85_high_count_24 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 24 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  have := facts.top
  have := inactiveVertices_card G
  exact reduced85_inactive_count_24 facts cap14 (by omega) stop done ret src nine ten

end Erdos151.GeneralLower.PaidDeletion
