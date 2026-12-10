import Order67ThirteenHighTwelveNoEightNineSevenExactSuccessor

/-! A selected five-spoke anchor excludes another marked low-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_maximum_five_spoke_omits_other_nonseven
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hpH : p ∈ H) (hpI : p ∈ I) (hp5 : spokes G H p = 5)
    (huH : u ∈ H) (huNe : u ≠ p) (hu6 : spokes G H u ≤ 6) : u ∉ I := by
  intro huI
  let S := I ∩ H
  have hpS : p ∈ S := mem_inter.mpr ⟨ hpI, hpH ⟩
  have huS : u ∈ S := mem_inter.mpr ⟨ huI, huH ⟩
  have hSub : ({p,u} : Finset (Fin 67)) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    . exact hpS
    . exact huS
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,u} : Finset (Fin 67))) (t := S)
    (f := fun z => 7 - spokes G H z) hSub (by intros; omega)
  simp [Ne.symm huNe] at hPair
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 2 at hDelta
  omega

#print axioms rank_twelve_maximum_five_spoke_omits_other_nonseven
end Erdos151.Order67
