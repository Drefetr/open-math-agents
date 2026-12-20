import order67_lean.master.Upper34
import order67_lean.master.SevenRows
import order67_lean.master.Prices34CleanE50
import order67_lean.master.Prices34CleanE40
import order67_lean.master.Prices34CleanE32
import order67_lean.master.Prices34E40
import order67_lean.master.Prices34CleanE26

/-! Above 30 the general debt cut leaves just one pair with at least
eight units of debt beyond internal excess. Cover it by a general
sevenfold price, then use the small cut to price the remaining bands. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem p34_clean50_grid : band33 p34_clean50 p34_clean50Root 543422714540277 50 2 0 7 32 = true :=
  by decide +kernel

theorem p34_clean40_grid : band33 p34_clean40 p34_clean40Root 377018800956544 40 5 0 7 32 = true :=
  by decide +kernel

theorem p34_clean32_grid : band33 p34_clean32 p34_clean32Root 199094475597760 32 4 0 7 32 = true :=
  by decide +kernel

theorem p34_e40_grid : band33 p34_e40 p34_e40Root 328897157089088 40 1 8 8 = true :=
  by decide +kernel

theorem p34_clean26_grid : band33 p34_clean26 p34_clean26Root 6113192045466 26 3 0 7 = true :=
  by decide +kernel

/-- The high-debt branch has internal excess at most 30. In the
small-debt branch, internal excess is at most 24. -/
theorem tight34 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 34) (tables : ShortTables) (floor : WitnessCore.OrderFloor G 28)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    (exc (J G) ≤ 24 ∧ debt G ≤ 37) ∨
    (26 ≤ exc (J G) ∧ exc (J G) ≤ 30 ∧ exc (J G) + 8 ≤ debt G ∧ debt G ≤ 38) := by
  obtain ⟨hi,db⟩ := debt34 f stop done eq floor nine ten
  have even := f.even
  by_cases lo : exc (J G) ≤ 24
  · exact .inl ⟨lo,by simpa only [debtCap34,if_pos lo] using db⟩
  have dh : debt G ≤ 57 := by
    unfold debtCap34 at db
    repeat' split at db
    all_goals omega
  have k := f.free
  have cap := f.cap
  have bad := f.bad
  have ex := f.individual
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have maxSize : supportSize G + 34 ≤ 67 := eq ▸ f.top
  have top : supportSize G ≤ 33 := by omega
  have room : 67 ≤ 5 + 34 + supportSize G := by omega
  have paid := force32_payment k cap stop bad (by omega) f.floor ex (by omega) nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have := crossing_identity k
  have := full_le_debt k cap
  by_cases b : exc (J G) + 8 ≤ debt G
  · by_cases low : exc (J G) ≤ 30
    · right
      refine ⟨by omega,low,b,?_⟩
      simpa only [debtCap34,if_neg lo,if_pos (show exc (J G) ≤ 38 by omega)] using db
    have unique : exc (J G) = 40 ∧ debt G = 48 := by
      unfold debtCap34 at db
      repeat' split at db
      all_goals omega
    have cost := Across.seven_bound (c := p34_e40) k cap tables floor ex top L fees eq
      p34_e40Root room (show exc (J G) ≤ 40 by omega) (by decide +kernel) dh
    have cut := band33_sound p34_e40_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact False.elim (exclude (seven_price_bound (clean := false) (by simp) k cap stop eq L h
      p34_e40_checked p34_e40_private cost cut) (by rw [p34_e40_upper]; decide) paid)
  exfalso
  have few : crossing G ≤ 7 := by omega
  have := small_cut_bounds k cap stop done few
  have small : 32 ≤ supportSize G := by omega
  have ample : 67 ≤ 1 + 34 + supportSize G := by omega
  by_cases h30 : exc (J G) ≤ 30
  · have cost := across_bound (c := p34_clean26) k cap tables f.floor ex (by omega) L fees eq
      p34_clean26Root room ⟨h30,by decide +kernel⟩
    have cut := band33_sound p34_clean26_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (clean_price few k cap stop eq L h p34_clean26_checked p34_clean26_private cost cut)
      (by rw [p34_clean26_upper]; decide) paid
  by_cases h38 : exc (J G) ≤ 38
  · have cost := Across.seven_bound (c := p34_clean32) k cap tables floor ex top L fees eq
      p34_clean32Root ample h38 (by decide +kernel) dh
    have cut := band33_sound p34_clean32_grid small maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (seven_price_bound (fun _ => few) k cap stop eq L h p34_clean32_checked
      p34_clean32_private cost cut) (by rw [p34_clean32_upper]; decide) paid
  by_cases h48 : exc (J G) ≤ 48
  · have cost := Across.seven_bound (c := p34_clean40) k cap tables floor ex top L fees eq
      p34_clean40Root ample h48 (by decide +kernel) dh
    have cut := band33_sound p34_clean40_grid small maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (seven_price_bound (fun _ => few) k cap stop eq L h p34_clean40_checked
      p34_clean40_private cost cut) (by rw [p34_clean40_upper]; decide) paid
  · have cost := Across.seven_bound (c := p34_clean50) k cap tables floor ex top L fees eq
      p34_clean50Root ample hi (by decide +kernel) dh
    have cut := band33_sound p34_clean50_grid small maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (seven_price_bound (fun _ => few) k cap stop eq L h p34_clean50_checked
      p34_clean50_private cost cut) (by rw [p34_clean50_upper]; decide) paid

end Erdos151.Order67.Master
