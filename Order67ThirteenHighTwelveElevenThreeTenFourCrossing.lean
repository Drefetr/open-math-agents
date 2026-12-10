import Order67ThirteenHighTwelveElevenThreeNoTenFiveOmission

/-! Saturation of all eight old-high contacts in the (10,4) branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- If the marked omission takes at least five old contacts (six when it does
not see the new high), then all eight old highs use their one available contact. -/
theorem rank_twelve_eight_three_five_contact_saturation
    {G : SimpleGraph (Fin 67)} {S O : Finset (Fin 67)} {q w : Fin 67}
    (hS8 : S.card = 8) (hO3 : O.card = 3) (hqS : q ∉ S) (hwO : w ∈ O)
    (hOut : ∀ z ∈ S, bareContacts G O z ≤ 1)
    (hIn : ∀ y ∈ O, 1 ≤ bareContacts G S y)
    (hSelected : ∀ y ∈ O, 2 ≤ bareContacts G (insert q S) y)
    (hqCap : bareContacts G O q ≤ 2)
    (hw5 : 5 ≤ bareContacts G S w)
    (hw6 : ¬ Bare G w q → 6 ≤ bareContacts G S w) :
    ∀ z ∈ S, bareContacts G O z = 1 := by
  let f := fun y => bareContacts G S y
  let E := O.erase w
  have hE2 : E.card = 2 := by change (O.erase w).card = 2; rw [card_erase_of_mem hwO, hO3]
  have hUpper := sum_le_sum hOut
  rw [sum_const, smul_eq_mul, mul_one, hS8] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) S O
  change (∑ y ∈ S, bareContacts G O y) = (∑ y ∈ O, f y) at hSwap
  have hErase := sum_erase_add O f hwO
  change (∑ y ∈ E, f y) + f w = ∑ y ∈ O, f y at hErase
  have hLower : 8 ≤ ∑ y ∈ O, f y := by
    by_cases hwq : Bare G w q
    · have hqCapE : bareContacts G E q ≤ 1 := by
        have hqw : Bare G q w := ⟨hwq.1.symm, fun ⟨z, hqz, hwz⟩ => hwq.2 ⟨z, hwz, hqz⟩⟩
        have he : (O.filter (Bare G q)).erase w = E.filter (Bare G q) := by
          ext x; simp [E, and_left_comm, and_assoc]
        have hwf : w ∈ O.filter (Bare G q) := mem_filter.mpr ⟨hwO, hqw⟩
        change (O.filter (Bare G q)).card ≤ 2 at hqCap
        change (E.filter (Bare G q)).card ≤ 1
        rw [← he, card_erase_of_mem hwf]
        omega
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
      change 5 ≤ f w at hw5
      omega
    · have hEach : ∀ y ∈ E, 1 ≤ f y := fun y hy => hIn y (mem_of_mem_erase hy)
      have hh := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one, hE2] at hh
      have hw := hw6 hwq
      change 6 ≤ f w at hw
      omega
  have hEq : (∑ z ∈ S, bareContacts G O z) = ∑ _z ∈ S, 1 := by
    simp only [sum_const, smul_eq_mul, mul_one, hS8]
    omega
  exact (sum_eq_sum_iff_of_le hOut).mp hEq

#print axioms rank_twelve_eight_three_five_contact_saturation
end Erdos151.Order67
