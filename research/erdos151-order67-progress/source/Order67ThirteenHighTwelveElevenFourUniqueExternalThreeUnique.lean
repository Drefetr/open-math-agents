import Order67ThirteenHighTwelveElevenFourUniqueTripleTen

/-! At most one external high has three old bare contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_unique_hub_external_three_old_unique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hUnique : ∀ z ∈ H, z ≠ u → bareDegree G z ≤ 10)
    (hx : x ∈ (H \ bareRow G u).erase u) (hy : y ∈ (H \ bareRow G u).erase u)
    (hx3 : 3 ≤ bareContacts G (bareRow G u ∩ H) x)
    (hy3 : 3 ≤ bareContacts G (bareRow G u ∩ H) y) : x = y := by
  by_contra hxy
  let S := bareRow G u ∩ H
  let W := (H \ bareRow G u).erase u
  have hCross := rank_twelve_eleven_four_unique_hub_external_crossing_excess c hH hAlpha hSpokes
    huH hu11 hu4 hUnique
  change (∑ z ∈ W, (bareContacts G S z - 2)) ≤ 1 at hCross
  have hSub : ({x,y} : Finset (Fin 67)) ⊆ W := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (s := ({x,y} : Finset (Fin 67))) (t := W)
    (f := fun z => bareContacts G S z - 2) hSub (by intros; omega)
  simp [hxy] at hh
  change 3 ≤ bareContacts G S x at hx3
  change 3 ≤ bareContacts G S y at hy3
  omega

#print axioms rank_twelve_eleven_four_unique_hub_external_three_old_unique
end Erdos151.Order67
