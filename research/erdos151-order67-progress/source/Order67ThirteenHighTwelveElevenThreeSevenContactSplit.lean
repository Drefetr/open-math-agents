import Order67ThirteenHighTwelveElevenThreeSelectedContacts

/-! Deducing six old contacts and a new contact from seven total contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- In the eight-to-three crossing, seven contacts through old highs and the
new high force at least six old contacts and a contact to the new high. -/
theorem rank_twelve_eight_three_seven_contacts_split
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)} {q w : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y)
    (hw : w ∈ O) (hSeven : 7 ≤ bareContacts G (insert q S) w) :
    6 ≤ bareContacts G S w ∧ Bare G w q := by
  let f := fun y => bareContacts G S y
  have hE2 : (O.erase w).card = 2 := by rw [card_erase_of_mem hw, hO3]
  have hLower := sum_le_sum (s := O.erase w)
    (show ∀ y ∈ O.erase w, 1 ≤ f y from by
      intro y hy
      exact hIn y (mem_of_mem_erase hy))
  rw [sum_const, smul_eq_mul, mul_one, hE2] at hLower
  have hErase := sum_erase_add O f hw
  have hUpper := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) S O
  change (∑ y ∈ S, bareContacts G O y) = (∑ y ∈ O, f y) at hSwap
  have hOldCap : bareContacts G S w ≤ 6 := by change f w ≤ 6; omega
  have hwq : Bare G w q := by
    by_contra hn
    have he : bareContacts G (insert q S) w = bareContacts G S w := by
      simp [bareContacts, filter_insert, hn]
    omega
  have hIns : bareContacts G (insert q S) w ≤ bareContacts G S w + 1 := by
    unfold bareContacts
    by_cases hqS : q ∈ S
    · simp [hqS]
    · simp [filter_insert, hwq, hqS]
  exact ⟨by omega, hwq⟩

#print axioms rank_twelve_eight_three_seven_contacts_split
end Erdos151.Order67
