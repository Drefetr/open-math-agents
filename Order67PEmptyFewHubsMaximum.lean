import Order67PEmptyMarkedUBudget

/-! Maximum thirteen-sets with at most five hubs retain at most one spoke of any omitted high. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_few_hubs_maximum_retains_at_most_one
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) (hu : u ∈ H) (huI : u ∉ I) :
    bareContacts G (I \ H) u ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  have hU5 : U.card ≤ 5 := hCount
  have hf : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hI13
  have hMark := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hI hu huI hf
  change 95 + U.card + bareContacts G (I \ H) u + _ + _ + _ ≤
    5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMark
  have hk : (I ∩ U).card ≤ U.card := card_le_card inter_subset_right
  by_cases hu8 : spokes G H u = 8
  · rw [if_pos hu8,hI13] at hMark
    have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
    have hSub : I ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hLess := card_le_card hSub
    rw [card_erase_of_mem huU] at hLess
    have hPos := card_pos.mpr ⟨u,huU⟩
    omega
  · rw [if_neg hu8,hI13] at hMark
    omega

#print axioms noP_few_hubs_maximum_retains_at_most_one
end Erdos151.Order67.ThirteenHighThirteen