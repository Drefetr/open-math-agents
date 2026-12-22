import Order67PEmptyEightMixedZeroPairTerminalShape

/-! Exact incidence counts for six targets and three discarded lows. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem six_targets_three_discards_exact
    {G : SimpleGraph (Fin 67)} {T C : Finset (Fin 67)}
    (hT : T.card = 6) (hC : C.card = 3)
    (hMeet : ∀ y ∈ T, 1 ≤ bareContacts G C y)
    (hCap : ∀ x ∈ C, bareContacts G T x ≤ 2) :
    (∀ y ∈ T, bareContacts G C y = 1) ∧ (∀ x ∈ C, bareContacts G T x = 2) := by
  have hLower := sum_le_sum (s := T) (f := fun _ => 1) hMeet
  rw [sum_const,smul_eq_mul,hT,mul_one] at hLower
  have hUpper := sum_le_sum (s := C) (g := fun _ => 2) hCap
  rw [sum_const,smul_eq_mul,hC] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) T C
  constructor
  · intro y hy
    have hh := sum_le_sum (s := T.erase y) (f := fun _ => 1)
      (fun z hz => hMeet z (mem_erase.mp hz).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hy,hT,mul_one] at hh
    have hAdd := sum_erase_add T (fun z => bareContacts G C z) hy
    have hMin := hMeet y hy
    omega
  · intro x hx
    have hh := sum_le_sum (s := C.erase x) (g := fun _ => 2)
      (fun z hz => hCap z (mem_erase.mp hz).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hC] at hh
    have hAdd := sum_erase_add C (fun z => bareContacts G T z) hx
    have hMax := hCap x hx
    omega

#print axioms six_targets_three_discards_exact
end Erdos151.Order67.ThirteenHighThirteen
