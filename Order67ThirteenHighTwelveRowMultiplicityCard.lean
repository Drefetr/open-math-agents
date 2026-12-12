import Order67ThirteenHighTwelveSortedRowMultiplicityCoverage

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-! List multiplicities equal the actual finite-set counts of row labels. -/
namespace Erdos151.Order67.MaximumCutTerra
open Finset
open scoped Classical

theorem rowMultiplicity_eq_card_filter {w : Nat} (m : Fin w → Nat) (a : Nat) :
    rowMultiplicity m a = ((univ : Finset (Fin w)).filter fun j => m j = a).card := by
  have hFin : (List.finRange w).toFinset = univ := by
    ext j
    simp
  have h := (List.nodup_finRange w).card_eq_countP (P := fun j => m j = a)
  rw [hFin] at h
  simpa [rowMultiplicity, List.ofFn_eq_map, List.count, List.countP_map, Bool.beq_eq_decide_eq, Function.comp_def] using h.symm

#print axioms rowMultiplicity_eq_card_filter
end Erdos151.Order67.MaximumCutTerra
