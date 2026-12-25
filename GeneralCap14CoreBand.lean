import GeneralCap14CoreBandGraph
import OrderCap14CoreBandNumerics.Certificates

/-! The cap-14 band exclusion with the scalar graph interface. -/
namespace Erdos151.GeneralLower.PaidDeletion

open Erdos151.GeneralContactEstimates

/-- Conditional exclusion at cap 14 for orders 85–97 from the two
witness floors and the scalar host contact inequality. -/
theorem reduced_cap14_band_excluded_core {n : Nat} {G : SimpleGraph (Fin n)}
    (lo : 85 ≤ n) (hi : n ≤ 97) (h4 : G.CliqueFree 4) (cap14 : safeSetCap n = 14)
    (cap : graphCap G (safeSetCap n)) (bad : ¬ Erdos151.General.Colourable G)
    (orderFloor : OrderFloor G 27)
    (excessFloor : ∀ Q, Witness G Q → (18 : Int) ≤ exc Q)
    (contact : 28*(∑ v : Fin n, graphPureExcess G (active G) v)+18*graphDebt G (active G)
      ≤ (((n+1)*(n-27) : Nat) : Int)) : False := by
  apply CoreBand.exclude lo hi h4 cap14 cap contact bad orderFloor excessFloor
  intro m low high
  have cases : m = 51 ∨ m = 52 ∨ m = 53 ∨ m = 54 ∨ m = 55 ∨ m = 56 ∨ m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 ∨ m = 61 ∨ m = 62 ∨ m = 63 ∨ m = 64 ∨ m = 65 ∨ m = 66 ∨ m = 67 ∨ m = 68 ∨ m = 69 ∨ m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 ∨ m = 74 ∨ m = 75 ∨ m = 76 ∨ m = 77 ∨ m = 78 ∨ m = 79 ∨ m = 80 ∨ m = 81 ∨ m = 82 ∨ m = 83 ∨ m = 84 ∨ m = 85 ∨ m = 86 ∨ m = 87 ∨ m = 88 ∨ m = 89 ∨ m = 90 ∨ m = 91 ∨ m = 92 ∨ m = 93 ∨ m = 94 ∨ m = 95 ∨ m = 96 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal51.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal52.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal53.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal54.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal55.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal56.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal57.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal58.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal59.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal60.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal61.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal62.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal63.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal64.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal65.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal66.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal67.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal68.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal69.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal70.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .priced rfl (by decide +kernel) Order85Numerics.Cap14CoreBand.Terminal71.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal72.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal73.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal74.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal75.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal76.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal77.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal78.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal79.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal80.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal81.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal82.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal83.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal84.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal85.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal86.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal87.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal88.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal89.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal90.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal91.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal92.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal93.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal94.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal95.certificate⟩⟩
  · exact ⟨⟨_, (by decide +kernel), .ordinary Order85Numerics.Cap14CoreBand.Terminal96.certificate⟩⟩

/-- Supply the scalar contact inequality through the established graph
contact theorem. The comparison floors require no additional inputs. -/
theorem reduced_cap14_band_excluded_of_sources {n : Nat} {G : SimpleGraph (Fin n)} {r : Fin n → Nat}
    {L : Links G r} (lo : 85 ≤ n) (hi : n ≤ 97)
    (facts : Facts G (defaultParams n)) (cap14 : safeSetCap n = 14)
    (done : Complete G) (ret : Retained L) (src : ContactSources n G r) : False :=
  reduced_cap14_band_excluded_core lo hi facts.free cap14 facts.safeCap facts.bad
    facts.floor facts.individual (CoreBand.scalarContact_of_sources lo cap14 facts.free done ret src)

end Erdos151.GeneralLower.PaidDeletion
