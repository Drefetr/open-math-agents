import General85HighCount27
import Order85High26Numerics.Certificates
import Order85High26Numerics.Extra25

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates
open Erdos151.Order67

/-- Conditional exclusion of at least 26 high vertices at order 85. -/
theorem reduced85_high_count_26 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 26 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  apply High26.exclude facts cap14 high stop done ret src nine ten
    (fun h => reduced85_inactive_count_27 facts cap14 h stop done ret src nine ten)
    (extra := Order85Numerics.High26.Extra25.potential)
  · intro k lo hi
    have h : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨_, Order85Numerics.High26.Depth16.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth17.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth18.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth19.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth20.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth21.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth22.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth23.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth24.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth25.certificate, (by decide +kernel), (by intro; rfl), (by intro; decide +kernel)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth26.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth27.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth28.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth29.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth30.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth31.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
    · exact ⟨⟨_, Order85Numerics.High26.Depth32.certificate, (by decide +kernel), (by omega), (by omega)⟩⟩
  · decide +kernel

end Erdos151.GeneralLower.PaidDeletion
