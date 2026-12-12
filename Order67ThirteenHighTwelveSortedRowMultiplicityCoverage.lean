import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn

/-! Sorted finite rows are uniquely determined by their bounded multiplicities. -/
namespace Erdos151.Order67.MaximumCutTerra

def rowMultiplicity {w : Nat} (m : Fin w → Nat) (a : Nat) : Nat :=
  (List.ofFn m).count a

theorem rowMultiplicity_le_width {w : Nat} (m : Fin w → Nat) (a : Nat) :
    rowMultiplicity m a ≤ w := by
  simpa [rowMultiplicity] using (List.count_le_length (a := a) (l := List.ofFn m))

theorem rowMultiplicity_eq_zero_of_bound {w bound : Nat} (m : Fin w → Nat)
    (hBound : ∀ j, m j < bound) {a : Nat} (ha : bound ≤ a) :
    rowMultiplicity m a = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hmem
  have := hBound j
  omega

theorem sorted_rows_eq_of_bounded_multiplicities {w bound : Nat} (m n : Fin w → Nat)
    (hm : Monotone m) (hn : Monotone n)
    (hmb : ∀ j, m j < bound) (hnb : ∀ j, n j < bound)
    (hCount : ∀ a < bound, rowMultiplicity m a = rowMultiplicity n a) : m = n := by
  apply List.ofFn_injective
  have hp : List.Perm (List.ofFn m) (List.ofFn n) := by
    apply List.perm_iff_count.mpr
    intro a
    by_cases ha : a < bound
    · exact hCount a ha
    · have hz := rowMultiplicity_eq_zero_of_bound m hmb (by omega : bound ≤ a)
      have hw := rowMultiplicity_eq_zero_of_bound n hnb (by omega : bound ≤ a)
      change rowMultiplicity m a = rowMultiplicity n a
      omega
  exact hp.eq_of_sortedLE hm.sortedLE_ofFn hn.sortedLE_ofFn

#print axioms rowMultiplicity_le_width
#print axioms rowMultiplicity_eq_zero_of_bound
#print axioms sorted_rows_eq_of_bounded_multiplicities
end Erdos151.Order67.MaximumCutTerra
