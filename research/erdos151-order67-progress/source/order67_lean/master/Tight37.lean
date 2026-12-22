import order67_lean.master.Upper37
import order67_lean.master.SevenFrontCut37
import order67_lean.master.Prices37E30T28
import order67_lean.master.Prices37E32T29
import order67_lean.master.Prices37E30T30
import order67_lean.master.Prices37E34T30
import order67_lean.master.Prices37E30T29W1322
import order67_lean.master.Prices37E30T29W1350

/-! The sevenfold price at each support order excludes all internal
excesses from 30 through 48 when there are eight or more crossing
marks. At order 29 and excess 30 split the width at 1350. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem band30T28 :
    checkFront37 p37_e30T28 p37_e30T28Root p37_e30T28Exterior
      28 30 10 0 1350 = true := by decide +kernel

private theorem band32T29 :
    checkFront37 p37_e32T29 p37_e32T29Root p37_e32T29Exterior
      29 32 9 0 1350 = true := by decide +kernel

private theorem band30T30 :
    checkFront37 p37_e30T30 p37_e30T30Root p37_e30T30Exterior
      30 30 2 0 1350 = true := by decide +kernel

private theorem band34T30 :
    checkFront37 p37_e34T30 p37_e34T30Root p37_e34T30Exterior
      30 34 8 0 1350 = true := by decide +kernel

private theorem band30T29W1322 :
    checkFront37 p37_e30T29W1322 p37_e30T29W1322Root p37_e30T29W1322Exterior
      29 30 1 2043484607752 1350 = true := by decide +kernel

private theorem band30T29W1350 :
    checkFront37 p37_e30T29W1350 p37_e30T29W1350Root p37_e30T29W1350Exterior
      29 30 1 0 1350 = true := by decide +kernel

theorem tight37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 37) (floor : WitnessCore.OrderFloor G 28)
    (lo : 22 ≤ exc (J G)) :
    debt G ≤ 57 ∧ exc (J G) ≤ 52 ∧ (8 ≤ crossing G → exc (J G) ≤ 28) := by
  obtain ⟨hi,db,large⟩ := bounds37 f stop done eq floor lo l.nine l.ten
  refine ⟨db,hi,?_⟩
  intro many
  have cap := large many
  have even := f.even
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have maxSize := f.top
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have gap : exc (J G) + 8 ≤ debt G := by omega
  apply Int.le_of_not_gt
  intro gt
  by_cases m : supportSize G = 28
  · exact closeFrontBand37 f stop done eq floor a.paths l gap db
      (width37_of_fixed p37_e30T28_checked) p37_e30T28_private (by rw [p37_e30T28_upper]; decide)
      band30T28 (by omega) (by omega) (by omega) (by omega) (.inl (Int.le_refl _)) (.inl rfl)
  by_cases n : supportSize G = 29
  · by_cases e : exc (J G) = 30
    · by_cases width : Selection.width G ≤ 1350
      · exact closeFrontBand37 f stop done eq floor a.paths l gap db
          p37_e30T29W1322_checked p37_e30T29W1322_private (by rw [p37_e30T29W1322_upper]; decide)
          band30T29W1322 (by omega) (by omega) (by omega) (by omega) (.inl (by decide +kernel)) (.inr (by omega))
      exact closeFrontBand37 f stop done eq floor a.paths l gap db
          p37_e30T29W1350_checked p37_e30T29W1350_private (by rw [p37_e30T29W1350_upper]; decide)
          band30T29W1350 (by omega) (by omega) (by omega) (by omega) (.inr (by omega)) (.inl rfl)
    exact closeFrontBand37 f stop done eq floor a.paths l gap db
        (width37_of_fixed p37_e32T29_checked) p37_e32T29_private (by rw [p37_e32T29_upper]; decide)
        band32T29 (by omega) (by omega) (by omega) (by omega) (.inl (Int.le_refl _)) (.inl rfl)
  by_cases edge : exc (J G) ≤ 32
  · exact closeFrontBand37 f stop done eq floor a.paths l gap db
      (width37_of_fixed p37_e30T30_checked) p37_e30T30_private (by rw [p37_e30T30_upper]; decide)
      band30T30 (by omega) (by omega) (by omega) (by omega) (.inl (Int.le_refl _)) (.inl rfl)
  exact closeFrontBand37 f stop done eq floor a.paths l gap db
      (width37_of_fixed p37_e34T30_checked) p37_e34T30_private (by rw [p37_e34T30_upper]; decide)
      band34T30 (by omega) (by omega) (by omega) (by omega) (.inl (Int.le_refl _)) (.inl rfl)

end Erdos151.Order67.Master
