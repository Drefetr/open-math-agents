import order67_lean.master.SevenFrontCut36
import order67_lean.master.Prices36E34
import order67_lean.master.Prices36E42
import order67_lean.master.Prices36CleanE36

/-! At least eight crossing marks force internal excess at most 32.
For fewer crossing marks the sevenfold comparison excludes the three
internal excesses 36, 38 and 40. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem checked34 : checkFront36 p36_e34 p36_e34Root p36_e34Exterior 34 4 = true :=
  by decide +kernel

private theorem checked42 : checkFront36 p36_e42 p36_e42Root p36_e42Exterior 42 3 = true :=
  by decide +kernel

private theorem cleanBand36 : band33 p36_clean36 p36_clean36Root 141548116893060 36 3 0 21 30 = true :=
  by decide +kernel

theorem tight36 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 36) (floor : WitnessCore.OrderFloor G 28) :
    debt G ≤ 57 ∧ exc (J G) ≤ 52 ∧
    (8 ≤ crossing G → exc (J G) ≤ 32) ∧
    (crossing G ≤ 7 → exc (J G) ≤ 34 ∨ 42 ≤ exc (J G)) := by
  obtain ⟨hi,db,large⟩ := bounds36 f stop done eq floor l.nine l.ten
  refine ⟨db,hi,?_⟩
  have even := f.even
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have maxSize : supportSize G + 36 ≤ 67 := eq ▸ f.top
  have top : supportSize G ≤ 31 := by omega
  have room : 67 ≤ 3 + 36 + supportSize G := by omega
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have := crossing_nonneg G
  constructor
  · intro many
    have e := large many
    have gap : exc (J G) + 8 ≤ debt G := by omega
    apply Int.le_of_not_gt
    intro gt
    by_cases b : exc (J G) ≤ 40
    · exact closeFrontBand36 f stop done eq floor a.paths l size top gap db p36_e34_checked p36_e34_private
        (by rw [p36_e34_upper]; decide) checked34 rfl room rfl rfl (by decide +kernel)
        (by omega) (by omega) (by omega) (show exc (J G) ≤ 40 by omega) (by decide +kernel)
    exact closeFrontBand36 f stop done eq floor a.paths l size top gap db p36_e42_checked p36_e42_private
      (by rw [p36_e42_upper]; decide) checked42 rfl room rfl rfl (by decide +kernel)
      (by omega) (by omega) (by omega) (show exc (J G) ≤ 46 by omega) (by decide +kernel)
  · intro few
    apply Classical.byContradiction
    intro middle
    have := small_cut_bounds f.free f.cap stop done few
    have small : 30 ≤ supportSize G := by omega
    have ample : 67 ≤ 1 + 36 + supportSize G := by omega
    obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
    have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
    have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
      (by omega) l.nine l.ten ret
    have cost := Across.seven_bound (c := p36_clean36) f.free f.cap a.paths floor f.individual
      (by omega) L (Selection32.validReduced12 l.nine l.ten) eq p36_clean36Root ample
      (show exc (J G) ≤ 40 by omega) (by decide +kernel) db
    have cut := band33_sound cleanBand36 small maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (seven_price_bound (fun _ => few) f.free f.cap stop eq L h
      p36_clean36_checked p36_clean36_private cost cut) (by rw [p36_clean36_upper]; decide) paid

end Erdos151.Order67.Master
