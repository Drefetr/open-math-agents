import GeneralHypothesisEquivalence67
import Order85AllCountsNumerics.Certificates

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates
open Erdos151.Order67

/-- Conditional order-85 exclusion for every inactive count. -/
theorem reduced85_excluded {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  apply AllCounts.exclude facts cap14 stop done ret src nine ten
  intro k lo hi
  have cases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth16.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth17.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth18.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth19.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth20.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth21.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth22.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth23.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth24.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth25.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth26.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth27.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth28.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth29.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth30.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth31.certificate, (by decide +kernel), (by decide +kernel)⟩⟩
  · exact ⟨⟨_, _, Order85Numerics.AllCounts.Depth32.certificate, (by decide +kernel), (by decide +kernel)⟩⟩

end Erdos151.GeneralLower.PaidDeletion
