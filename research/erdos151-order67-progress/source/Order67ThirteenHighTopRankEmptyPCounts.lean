import Order67ThirteenHighSixPComplete
import Order67PEmptySixComplete
import Order67PEmptyFourComplete

/-! Only five and eight eight-spoke highs remain at independence thirteen. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem thirteen_high_top_rank_eight_spoke_counts
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 13) :
    let H := (univ : Finset (Fin 67)).filter fun v => 6 ≤ bareDegree G v
    let n := (H.filter fun y => spokes G H y = 8).card
    eightTenHighs G H = ∅ ∧ (n = 5 ∨ n = 8) := by
  intro H n
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _,hLarge⟩)
  have hSpokes (v : Fin 67) (_ : v ∈ H) : spokes G H v ≤ 8 :=
    thirteen_thirteen_spokes_le_eight hG hNo14 hLow v
  have hP : eightTenHighs G H = ∅ := thirteen_high_top_rank_P_empty hG hHigh hNo14 hAlpha
  refine ⟨hP,?_⟩
  rcases noP_remaining_eight_spoke_hub_counts hG hNo14 hH hLow hSpokes hAlpha hP with h4 | h5 | h6 | h8
  · exact (noP_four_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hP h4).elim
  · exact Or.inl h5
  · exact (noP_six_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hP h6).elim
  · exact Or.inr h8

#print axioms thirteen_high_top_rank_eight_spoke_counts
end Erdos151.Order67.ThirteenHighThirteen
