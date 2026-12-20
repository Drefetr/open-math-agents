import order67_lean.master.Band33
import order67_lean.master.Prices33E22
import order67_lean.master.Prices33CleanE22
import order67_lean.master.Prices33E26
import order67_lean.master.Prices33CleanE26
import order67_lean.master.Prices33E32
import order67_lean.master.Prices33E34
import order67_lean.master.Prices33CleanE34
import order67_lean.master.Prices33CleanE40
import order67_lean.master.Prices33CleanE48
import order67_lean.master.Prices33CleanE54

/-! At 33 highs, split by the gap between debt and internal excess.
Up to seven units the exterior is free of marks. At higher debt
all exterior columns remain in the price test. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem p33_e22_grid : band33 p33_e22 p33_e22Root 25633004982004 22 2 8 185 = true :=
  by decide +kernel

theorem p33_clean22_grid : band33 p33_clean22 p33_clean22Root 0 22 2 0 7 = true :=
  by decide +kernel

theorem p33_e26_grid : band33 p33_e26 p33_e26Root 1190042083664 26 3 8 185 = true :=
  by decide +kernel

theorem p33_clean26_grid : band33 p33_clean26 p33_clean26Root 10154666666678 26 3 0 7 = true :=
  by decide +kernel

theorem p33_e32_grid : band33 p33_e32 p33_e32Root 3262041143516 32 1 0 185 = true :=
  by decide +kernel

theorem p33_e34_grid : band33 p33_e34 p33_e34Root 0 34 24 8 185 = true :=
  by decide +kernel

theorem p33_clean34_grid : band33 p33_clean34 p33_clean34Root 0 34 3 0 7 = true :=
  by decide +kernel

theorem p33_clean40_grid : band33 p33_clean40 p33_clean40Root 48255919540834 40 4 0 7 = true :=
  by decide +kernel

theorem p33_clean48_grid : band33 p33_clean48 p33_clean48Root 0 48 3 0 7 = true :=
  by decide +kernel

theorem p33_clean54_grid : band33 p33_clean54 p33_clean54Root 18249422454772 54 14 0 7 = true :=
  by decide +kernel

theorem upper33 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (eq : Reduction.highCount G = 33)
    (tables : ShortTables) (floor : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) :
    exc (J G) ≤ 20 := by
  have hi := (ceiling33 k cap eq L (fromInputs h stop)).2
  have := support_bound k cap
  have maxSize : supportSize G + 33 ≤ 67 := by omega
  have top : supportSize G ≤ 34 := by omega
  have fl : WitnessCore.OrderFloor G 27 := fun _ w => Nat.le_trans (by decide : 27 ≤ 28) (floor _ w)
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 6 + 33 + supportSize G := by omega
  have paid := force32_payment k cap stop bad (by omega) fl ex (by omega) nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  have := crossing_identity k
  have := full_le_debt k cap
  apply Int.le_of_not_gt
  intro gt
  by_cases h22 : exc (J G) ≤ 24
  · by_cases b : 8 + exc (J G) ≤ debt G
    · have cost := across_bound (c := p33_e22) k cap tables fl ex (by omega) L fees eq
        p33_e22Root room ⟨show exc (J G) ≤ 24 by omega,by decide +kernel⟩
      have cut := band33_sound p33_e22_grid size maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (across_price k cap stop eq L h p33_e22_checked p33_e22_private cost cut)
        (by rw [p33_e22_upper]; decide) paid
    have few : crossing G ≤ 7 := by omega
    have cost := across_bound (c := p33_clean22) k cap tables fl ex (by omega) L fees eq
      p33_clean22Root room ⟨show exc (J G) ≤ 24 by omega,by decide +kernel⟩
    have cut := band33_sound p33_clean22_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (clean_price few k cap stop eq L h p33_clean22_checked p33_clean22_private cost cut)
      (by rw [p33_clean22_upper]; decide) paid
  by_cases h26 : exc (J G) ≤ 30
  · by_cases b : 8 + exc (J G) ≤ debt G
    · have cost := across_bound (c := p33_e26) k cap tables fl ex (by omega) L fees eq
        p33_e26Root room ⟨show exc (J G) ≤ 30 by omega,by decide +kernel⟩
      have cut := band33_sound p33_e26_grid size maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (across_price k cap stop eq L h p33_e26_checked p33_e26_private cost cut)
        (by rw [p33_e26_upper]; decide) paid
    have few : crossing G ≤ 7 := by omega
    have cost := across_bound (c := p33_clean26) k cap tables fl ex (by omega) L fees eq
      p33_clean26Root room ⟨show exc (J G) ≤ 30 by omega,by decide +kernel⟩
    have cut := band33_sound p33_clean26_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (clean_price few k cap stop eq L h p33_clean26_checked p33_clean26_private cost cut)
      (by rw [p33_clean26_upper]; decide) paid
  by_cases h32 : exc (J G) ≤ 32
  · have cost := across_bound (c := p33_e32) k cap tables fl ex (by omega) L fees eq
      p33_e32Root room ⟨show exc (J G) ≤ 32 by omega,by decide +kernel⟩
    have cut := band33_sound p33_e32_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (across_price k cap stop eq L h p33_e32_checked p33_e32_private cost cut)
      (by rw [p33_e32_upper]; decide) paid
  by_cases b : 8 + exc (J G) ≤ debt G
  · have cost := Across.zero_bound (c := p33_e34) (r := r) k cap eq p33_e34Root room
      (by decide +kernel)
    have cut := band33_sound p33_e34_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (across_price k cap stop eq L h p33_e34_checked p33_e34_private cost cut)
      (by rw [p33_e34_upper]; decide) paid
  have few : crossing G ≤ 7 := by omega
  by_cases h38 : exc (J G) ≤ 38
  · have cost := Across.zero_bound (c := p33_clean34) (r := r) k cap eq p33_clean34Root room
      (by decide +kernel)
    have cut := band33_sound p33_clean34_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (clean_price few k cap stop eq L h p33_clean34_checked p33_clean34_private cost cut)
      (by rw [p33_clean34_upper]; decide) paid
  by_cases h46 : exc (J G) ≤ 46
  · have cost := Across.bare_bound33 (c := p33_clean40) k cap tables floor ex top L fees eq
      p33_clean40Root room (by omega)
    have cut := band33_sound p33_clean40_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (bare_price33 few k cap stop eq L h p33_clean40_checked p33_clean40_private cost cut)
      (by rw [p33_clean40_upper]; decide) paid
  by_cases h52 : exc (J G) ≤ 52
  · have cost := Across.zero_bound (c := p33_clean48) (r := r) k cap eq p33_clean48Root room
      (by decide +kernel)
    have cut := band33_sound p33_clean48_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (clean_price few k cap stop eq L h p33_clean48_checked p33_clean48_private cost cut)
      (by rw [p33_clean48_upper]; decide) paid
  have cost := Across.zero_bound (c := p33_clean54) (r := r) k cap eq p33_clean54Root room
    (by decide +kernel)
  have cut := band33_sound p33_clean54_grid size maxSize (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact exclude (clean_price few k cap stop eq L h p33_clean54_checked p33_clean54_private cost cut)
    (by rw [p33_clean54_upper]; decide) paid

end Erdos151.Order67.Master
