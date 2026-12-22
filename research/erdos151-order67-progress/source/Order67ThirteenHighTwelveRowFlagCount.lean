import Order67ThirteenHighTwelveRowMultiplicityCard

/-! Boolean row-list counts are the actual finite counts of their indices. -/
namespace Erdos151.Order67.MaximumCutTerra
open Finset
open scoped Classical

theorem row_flag_count_eq_card {w : Nat} (m : Fin w → Nat) (p : Nat → Bool) :
    (List.ofFn m).countP p = ((univ : Finset (Fin w)).filter fun j => p (m j) = true).card := by
  have hFin : (List.finRange w).toFinset = univ := by ext j; simp
  have h := (List.nodup_finRange w).card_eq_countP (P := fun j => p (m j) = true)
  rw [hFin] at h
  simpa [List.ofFn_eq_map, List.countP_map, Function.comp_def] using h.symm

#print axioms row_flag_count_eq_card
end Erdos151.Order67.MaximumCutTerra
