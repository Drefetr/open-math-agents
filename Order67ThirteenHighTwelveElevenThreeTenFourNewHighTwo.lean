import Order67ThirteenHighTwelveElevenThreeTenFourProbeExcess

/-! The new high has two bare contacts to the omitted triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_eight_three_five_contact_new_high_two_contacts
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)} {q w : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3) (hqS : q ∉ S) (hwO : w ∈ O)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hSelected : ∀ y ∈ O, 2 ≤ bareContacts G (insert q S) y)
    (hw5 : 5 ≤ bareContacts G S w)
    (hw6 : ¬ Bare G w q → 6 ≤ bareContacts G S w) :
    2 ≤ bareContacts G O q := by
  by_contra! hqCap
  let f := fun y => bareContacts G S y
  let E := O.erase w
  have hE2 : E.card = 2 := by change (O.erase w).card = 2; rw [card_erase_of_mem hwO, hO3]
  have hUpper := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) S O
  change (∑ y ∈ S, bareContacts G O y) = (∑ y ∈ O, f y) at hSwap
  have hErase := sum_erase_add O f hwO
  change (∑ y ∈ E, f y) + f w = ∑ y ∈ O, f y at hErase
  have hSelectedE : ∀ y ∈ E, 2 ≤ f y + (if Bare G y q then 1 else 0) := by
    intro y hy
    have hyO := mem_of_mem_erase hy
    have hh := hSelected y hyO
    by_cases hyq : Bare G y q
    · have he : bareContacts G (insert q S) y ≤ f y + 1 := by
        simp [bareContacts, filter_insert, hyq, hqS, f]
      simp only [hyq, ite_true]
      omega
    · have he : bareContacts G (insert q S) y = f y := by
        simp [bareContacts, filter_insert, hyq, f]
      simp only [hyq, ite_false, add_zero]
      omega
  have hSum := sum_le_sum hSelectedE
  rw [sum_add_distrib, sum_const, smul_eq_mul, hE2] at hSum
  have hPairCount : (∑ y ∈ E, if Bare G y q then 1 else 0) = bareContacts G E q := by
    unfold bareContacts
    rw [← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hyq⟩
      exact ⟨hy, ⟨hyq.1.symm, fun ⟨z, hqz, hyz⟩ => hyq.2 ⟨z, hyz, hqz⟩⟩⟩
    · rintro ⟨hy, hqy⟩
      exact ⟨hy, ⟨hqy.1.symm, fun ⟨z, hyz, hqz⟩ => hqy.2 ⟨z, hqz, hyz⟩⟩⟩
  rw [hPairCount] at hSum
  have hqCapE : bareContacts G E q ≤ 1 := by
    have hs : E ⊆ O := erase_subset w O
    have hh := card_le_card (filter_subset_filter (Bare G q) hs)
    change bareContacts G E q ≤ bareContacts G O q at hh
    omega
  by_cases hwq : Bare G w q
  · have hqw : Bare G q w := ⟨hwq.1.symm, fun ⟨z, hqz, hwz⟩ => hwq.2 ⟨z, hwz, hqz⟩⟩
    have he : (O.filter (Bare G q)).erase w = E.filter (Bare G q) := by
      ext x; simp [E, and_assoc]
    have hwf : w ∈ O.filter (Bare G q) := mem_filter.mpr ⟨hwO, hqw⟩
    have hqEzero : bareContacts G E q = 0 := by
      have hqCap1 : (O.filter (Bare G q)).card ≤ 1 := by
        change bareContacts G O q ≤ 1
        omega
      change (E.filter (Bare G q)).card = 0
      rw [← he, card_erase_of_mem hwf]
      omega
    change 5 ≤ f w at hw5
    omega
  · have hw := hw6 hwq
    change 6 ≤ f w at hw
    omega

#print axioms rank_twelve_eight_three_five_contact_new_high_two_contacts
end Erdos151.Order67