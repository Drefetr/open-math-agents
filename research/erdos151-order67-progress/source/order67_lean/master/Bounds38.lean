import order67_lean.master.Ceiling38
import order67_lean.master.CutBounds
import order67_lean.master.Prices38E52
import order67_lean.master.Prices38CleanE54
import order67_lean.master.Union38

/-! The active excess and debt at thirty-eight highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

private theorem big_grid :
    union38 p38_e52 p38_e52Root 213453414020 52 62 false = true := by decide +kernel

private theorem small_grid :
    union38 p38_clean54 p38_clean54Root 2178705108614 54 58 true = true := by decide +kernel

theorem bounds38 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 38) (floor : WitnessCore.OrderFloor G 28)
    (lo : 22 ≤ exc (J G)) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    exc (J G) ≤ 52 ∧ debt G ≤ 61 ∧ (8 ≤ crossing G → exc (J G) ≤ 50) ∧
      (debt G ≤ exc (J G) + 7 → debt G ≤ 57) := by
  have k := f.free
  have cap := f.cap
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have hi := (ceiling38 k cap eq L (fromInputs h stop)).2
  have := support_bound k cap
  have maxSize : supportSize G + 38 ≤ 67 := by omega
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 1 + 38 + supportSize G := by omega
  have paid := force32_payment k cap stop f.bad (by omega) f.floor f.individual (by omega) nine ten ret
  have d := internal_le_debt k cap
  have debtHi : debt G ≤ 145 := by have := debt_upper G; omega
  have even := internal_even G
  have := crossing_identity k
  have := full_le_debt k cap
  by_cases clean : debt G ≤ exc (J G) + 7
  · have few : crossing G ≤ 7 := by omega
    suffices ¬ (54 ≤ exc (J G) ∨ 58 ≤ debt G) by omega
    intro high
    have cost := Across.zero_bound (c := p38_clean54) (r := r) k cap eq p38_clean54Root room
      (by decide +kernel)
    have cut := union38_sound small_grid size maxSize lo hi (by omega) d debtHi
      ⟨fun _ => clean,fun _ => rfl⟩ high
    exact exclude (clean_price few k cap stop eq L h p38_clean54_checked p38_clean54_private cost cut)
      (by rw [p38_clean54_upper]; decide) paid
  suffices ¬ (52 ≤ exc (J G) ∨ 62 ≤ debt G) by omega
  intro high
  have cost := Across.zero_bound (c := p38_e52) (r := r) k cap eq p38_e52Root room
    (by decide +kernel)
  have cut := union38_sound big_grid size maxSize lo hi (by omega) d debtHi
    (by simp [clean]) high
  exact exclude (across_price k cap stop eq L h p38_e52_checked p38_e52_private cost cut)
    (by rw [p38_e52_upper]; decide) paid

end Erdos151.Order67.Master
