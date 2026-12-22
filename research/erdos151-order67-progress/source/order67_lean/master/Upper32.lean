import order67_lean.master.Exclude31
import order67_lean.master.Force32Walk
import order67_lean.master.Prices32E22
import order67_lean.master.Prices32E26
import order67_lean.master.Prices32E40
import order67_lean.master.Prices32E54

/-! At H = 32 at most 35 vertices are live. The loss uses the sharper
drop for three or more forced neighbours. Active contact prices handle
the first two intervals, and ordinary weighted prices handle the rest. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem slice32_22 : acrossGrid p32_e22 p32_e22Root 27423863858448 22 2 loss32 = true := by decide +kernel
theorem slice32_26 : acrossGrid p32_e26 p32_e26Root 3760913665494 26 3 loss32 = true := by decide +kernel
theorem slice32_40 : priceGrid p32_e40 30 12 loss32 = true := by decide +kernel
theorem slice32_54 : priceGrid p32_e54 54 18 loss32 = true := by decide +kernel

theorem upper32 (k : K4Free G) (cap : Cap G) (stop : NoSigning G) (done : Complete G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 32)
    (tables : ShortTables) (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (size : 27 ≤ supportSize G) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) : exc (J G) ≤ 20 := by
  have := support_bound k cap
  have top : supportSize G ≤ 35 := by omega
  have paid := force32_payment k cap stop bad top fl ex hi nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  apply Int.le_of_not_gt
  intro gt
  by_cases h22 : exc (J G) ≤ 24
  · have cost := across_bound (c := p32_e22) k cap tables fl ex (by omega) L fees eq p32_e22Root
      (show 67 ≤ 8 + 32 + supportSize G by omega) ⟨h22,by decide +kernel⟩
    have cut := acrossGrid_sound slice32_22 size (show supportSize G + 32 ≤ 67 by omega)
      (by omega) (by omega) (by omega) d (by omega)
    exact exclude (across_price k cap stop eq L h p32_e22_checked p32_e22_private cost cut)
      (by rw [p32_e22_upper]; decide) paid
  by_cases h26 : exc (J G) ≤ 30
  · have cost := across_bound (c := p32_e26) k cap tables fl ex (by omega) L fees eq p32_e26Root
      (show 67 ≤ 8 + 32 + supportSize G by omega) ⟨h26,by decide +kernel⟩
    have cut := acrossGrid_sound slice32_26 size (show supportSize G + 32 ≤ 67 by omega)
      (by omega) (by omega) (by omega) d (by omega)
    exact exclude (across_price k cap stop eq L h p32_e26_checked p32_e26_private cost cut)
      (by rw [p32_e26_upper]; decide) paid
  by_cases h40 : exc (J G) ≤ 52
  · have cost := root_nonneg (c := p32_e40) k cap done tables fl ex (by omega) L fees eq
      p32_e40Root (.inl ⟨rfl,rfl⟩)
    have cut := priceGrid_sound slice32_40 size (by omega) (by omega) (by omega) d (by omega)
    exact exclude (middle_price k cap stop eq L h p32_e40_checked cost p32_e40_private cut)
      (by rw [p32_e40_upper]; decide) paid
  have cost := root_nonneg (c := p32_e54) k cap done tables fl ex (by omega) L fees eq
    p32_e54Root (.inl ⟨rfl,rfl⟩)
  have cut := priceGrid_sound slice32_54 size (by omega) (by omega) (by omega) d (by omega)
  exact exclude (middle_price k cap stop eq L h p32_e54_checked cost p32_e54_private cut)
    (by rw [p32_e54_upper]; decide) paid

end Erdos151.Order67.Master
