import General85HighCount24
import Order85High23Numerics.Certificates
import Order85High23Numerics.Extra22

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates
open Erdos151.Order67

/-- Conditional exclusion of at least 23 high vertices at order 85. -/
theorem reduced85_high_count_23 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 23 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  apply High23.exclude facts cap14 high stop done ret src nine ten
    (fun h => reduced85_inactive_count_24 facts cap14 h stop done ret src nine ten)
    (aux := Order85Numerics.High23.EvenTerminal.Extra22.potential)
  · intro k lo hi
    have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, Order85Numerics.High23.Depth16.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth17.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth18.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth19.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth20.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth21.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth22.certificate, (by decide +kernel), (by intro; rfl), (by intro; decide +kernel)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth23.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth24.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth25.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth26.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth27.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth28.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth29.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth30.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth31.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High23.Depth32.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
  · decide +kernel

end Erdos151.GeneralLower.PaidDeletion
