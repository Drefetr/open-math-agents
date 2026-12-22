import Order67ThirteenHighTwelveElevenThreeNewHighProfiles

/-! Saturation of old-to-omitted contacts around a large omitted high. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- If one omitted high takes six of the eight available contacts, every other
omitted high receives exactly one. -/
theorem rank_twelve_eight_three_six_contact_saturation
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)} {w x : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y)
    (hw : w ∈ O) (hx : x ∈ O) (hxw : x ≠ w)
    (hw6 : 6 ≤ bareContacts G S w) : bareContacts G S x = 1 := by
  let f := fun y => bareContacts G S y
  have hxE : x ∈ O.erase w := mem_erase.mpr ⟨hxw, hx⟩
  have hE2 : (O.erase w).card = 2 := by rw [card_erase_of_mem hw, hO3]
  have hEE1 : ((O.erase w).erase x).card = 1 := by rw [card_erase_of_mem hxE, hE2]
  have hLower := sum_le_sum (s := (O.erase w).erase x)
    (show ∀ y ∈ (O.erase w).erase x, 1 ≤ f y from by
      intro y hy
      exact hIn y (mem_of_mem_erase (mem_of_mem_erase hy)))
  rw [sum_const, smul_eq_mul, mul_one, hEE1] at hLower
  have hEraseX := sum_erase_add (O.erase w) f hxE
  have hEraseW := sum_erase_add O f hw
  have hUpper := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) S O
  change (∑ y ∈ S, bareContacts G O y) = (∑ y ∈ O, f y) at hSwap
  have hxLow := hIn x hx
  change 1 ≤ f x at hxLow
  change 6 ≤ f w at hw6
  change f x = 1
  omega

#print axioms rank_twelve_eight_three_six_contact_saturation
end Erdos151.Order67
