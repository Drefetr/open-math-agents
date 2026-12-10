import Order67PEmptyMarkedUBudget
import Order67PEmptyMaximumBudget

/-! Maximum thirteen-sets with four hubs select every hub and retain no low spokes of omitted highs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_hubs_maximum_equality
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    let U := H.filter fun y => spokes G H y = 8
    U ⊆ I ∧ (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 0 ∧
      (∀ y ∉ H, bareContacts G I y ≤ 2) ∧
      (∀ u ∈ H, u ∉ I → bareContacts G (I \ H) u = 0) := by
  intro U
  have hU4 : U.card = 4 := hCount
  let k := (I ∩ U).card
  let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
  let E := ∑ y ∈ lows H, (bareContacts G I y - 2)
  have hB := noP_maximum_low_excess_budget hG hNo14 hH hLow hSpokes hAlpha hP hI hI13
  change 4 + U.card + δ + E ≤ 2 * k at hB
  have hk4 : k ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  have hk : k = 4 := by omega
  have hUI : U ⊆ I := by
    have he : I ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by change U.card ≤ k; omega)
    exact he ▸ inter_subset_left
  refine ⟨hUI,by change δ = 0; omega,?_,?_⟩
  · intro y hyH
    have hyL : y ∈ lows H := mem_sdiff.mpr ⟨mem_univ _,hyH⟩
    have hOne := single_le_sum (s := lows H) (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) hyL
    change bareContacts G I y - 2 ≤ E at hOne
    omega
  · intro u huH huI
    have hn8 : spokes G H u ≠ 8 := fun h => huI (hUI (mem_filter.mpr ⟨huH,h⟩))
    have hf : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
    have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hI huH huI hf
    change 95 + U.card + bareContacts G (I \ H) u + _ + _ + _ ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hm
    rw [if_neg hn8,hI13] at hm
    omega

#print axioms noP_four_hubs_maximum_equality
end Erdos151.Order67.ThirteenHighThirteen