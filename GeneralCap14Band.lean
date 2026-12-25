import GeneralCap14BandGraph
import OrderCap14BandNumerics.Certificates

namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.Order67
open Erdos151.GeneralContactEstimates

/-- Conditional cap-14 exclusion throughout orders 85 to 97. -/
theorem reduced_cap14_band_excluded {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (hi : n ≤ 97)
    (facts : Facts G (defaultParams n)) (cap14 : safeSetCap n = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources n G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  apply Band.exclude lo hi facts cap14 stop done ret src nine ten
  intro m low high
  have cases : m = 51 ∨ m = 52 ∨ m = 53 ∨ m = 54 ∨ m = 55 ∨ m = 56 ∨ m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 ∨ m = 61 ∨ m = 62 ∨ m = 63 ∨ m = 64 ∨ m = 65 ∨ m = 66 ∨ m = 67 ∨ m = 68 ∨ m = 69 ∨ m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 ∨ m = 74 ∨ m = 75 ∨ m = 76 ∨ m = 77 ∨ m = 78 ∨ m = 79 ∨ m = 80 ∨ m = 81 ∨ m = 82 ∨ m = 83 ∨ m = 84 ∨ m = 85 ∨ m = 86 ∨ m = 87 ∨ m = 88 ∨ m = 89 ∨ m = 90 ∨ m = 91 ∨ m = 92 ∨ m = 93 ∨ m = 94 ∨ m = 95 ∨ m = 96 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal51.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal52.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal53.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal54.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal55.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal56.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal57.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal58.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal59.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal60.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal61.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal62.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal63.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal64.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal65.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal66.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal67.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14Band.Terminal68.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal69.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal70.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal71.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal72.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal73.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal74.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal75.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal76.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal77.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal78.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal79.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal80.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal81.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal82.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal83.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal84.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal85.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal86.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal87.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal88.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal89.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal90.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal91.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal92.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal93.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal94.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal95.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14Band.Terminal96.certificate⟩⟩

end Erdos151.GeneralLower.PaidDeletion
