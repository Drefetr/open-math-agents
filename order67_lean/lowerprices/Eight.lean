import order67_lean.lowerprices.Excess
import order67_lean.lowerprices.P26_e8

/-! A direct terminal cut. The loss belongs to the chosen vertex, and the
same vertex is used in the comparison and the cut inequality. -/
namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33
variable {G : Host} {k : V → Nat}

theorem exclude26_e8 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (bad : ¬ Colourable (marked G)) (L : Links G k) (h : Inputs L)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (fl : Weighted66 G) (pair : Pair66 G k) (small : exc (J G) ≤ 14) : False := by
  obtain ⟨x,hx,good,z,_⟩ := e8_cut h4 cap (by omega) bad floor den small
  have row := one_row h4 cap fl pair small hx good
  have cut : CutRow P26_e8.book G (oneLoss G x) := by
    change scale * (39 * oneLoss G x + 3 * bonus (exc (J G))) -
      (466249517 * (supportSize G : Int) + 6259116567 * exc (J G) +
       917647059 * debt G) + (-3894651140) ≤ 0
    omega
  exact no_slice h4 cap H L h P26_e8.columns P26_e8.privOK rfl
    (by rw [P26_e8.result]; decide) cut row

theorem residual26 (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (bad : ¬ Colourable (marked G)) (L : Links G k) (h : Inputs L)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (fl : Weighted66 G) (pair : Pair66 G k) :
    16 ≤ exc (J G) ∧ exc (J G) ≤ 92 ∧ exc (J G) % 2 = 0 ∧
    full G = exc (J G) + crossing G ∧ full G ≤ 93 := by
  have low : ¬ exc (J G) ≤ 14 := exclude26_e8 h4 cap H bad L h floor den fl pair
  obtain ⟨f,e,_⟩ := excess26 h4 cap H L h
  have even := internal_even G
  exact ⟨by omega,e,even,crossing_identity h4,f⟩

end Erdos151.Order67.LowerPrices
