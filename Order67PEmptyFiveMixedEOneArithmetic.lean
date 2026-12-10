import Order67PEmptyFiveMixedEOneTopology

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset

/-- A three term sum with one ten and two nines. -/
theorem eOne_three_term_sum {α : Type} [DecidableEq α] (Y : Finset α)
    (d : α) (f : α → Nat) (hcard : Y.card = 3) (hd : d ∈ Y)
    (hdval : f d = 10)
    (hrest : ∀ x ∈ Y, x ≠ d → f x = 9) : (∑ x ∈ Y, f x) = 28 := by
  have hEraseCard : (Y.erase d).card = 2 := by
    rw [card_erase_of_mem hd, hcard]
  have hRestSum : (∑ x ∈ Y.erase d, f x) = 18 := by
    have hEq : (∑ x ∈ Y.erase d, f x) = ∑ x ∈ Y.erase d, (9 : Nat) := by
      apply sum_congr rfl
      intro x hx
      exact hrest x (mem_of_mem_erase hx) (mem_erase.mp hx).1
    rw [hEq, sum_const, smul_eq_mul, hEraseCard]
  have hSplit := sum_sdiff (f := f) (show ({d} : Finset α) ⊆ Y from singleton_subset_iff.mpr hd)
  have hErase : Y.erase d = Y \ {d} := by ext x; simp [and_comm]
  rw [← hErase] at hSplit
  have hSplit' : (∑ x ∈ Y.erase d, f x) + f d = ∑ x ∈ Y, f x := by
    simpa [hd] using hSplit
  rw [hRestSum, hdval] at hSplit'
  omega

end Erdos151.Order67.ThirteenHighThirteen

#print axioms Erdos151.Order67.ThirteenHighThirteen.eOne_three_term_sum
