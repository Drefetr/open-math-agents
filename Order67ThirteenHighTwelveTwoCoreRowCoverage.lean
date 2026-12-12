import Order67ThirteenHighTwelveSortedRowMultiplicityCoverage

import Mathlib.Tactic.IntervalCases

/-! Every sorted two-core row tuple is exactly four count blocks. -/
namespace Erdos151.Order67.MaximumCutTerra

def twoCoreBlocks (c0 c1 c2 c3 : Nat) : List Nat :=
  List.replicate c0 0 ++ List.replicate c1 1 ++ List.replicate c2 2 ++ List.replicate c3 3

theorem count_four_total (l : List Nat) (h : ∀ x ∈ l, x < 4) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 4 := h a (by simp)
    have hl : ∀ x ∈ l, x < 4 := by intro x hx; exact h x (by simp [hx])
    have hrec := ih hl
    interval_cases a <;> simp_all <;> omega

theorem twoCoreBlocks_sorted (c0 c1 c2 c3 : Nat) :
    (twoCoreBlocks c0 c1 c2 c3).SortedLE := by
  simp [twoCoreBlocks, List.sortedLE_iff_pairwise, List.pairwise_append]
  intro _ b hb
  rcases hb with h | h <;> omega

theorem two_core_sorted_rows_covered (m : Fin 11 → Nat)
    (hm : Monotone m) (hb : ∀ j, m j < 4) :
    ∃ c0 c1 c2 c3 : Nat, c0 + c1 + c2 + c3 = 11 ∧
      List.ofFn m = twoCoreBlocks c0 c1 c2 c3 := by
  let l := List.ofFn m
  have hl : ∀ x ∈ l, x < 4 := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hb i
  refine ⟨l.count 0,l.count 1,l.count 2,l.count 3,?_,?_⟩
  · simpa [l] using count_four_total l hl
  · have hp : List.Perm l (twoCoreBlocks (l.count 0) (l.count 1) (l.count 2) (l.count 3)) := by
      apply List.perm_iff_count.mpr
      intro a
      by_cases ha : a < 4
      · interval_cases a <;> simp [twoCoreBlocks, List.count_replicate]
      · have hz : a ∉ l := fun ham => by have := hl a ham; omega
        have hc : l.count a = 0 := List.count_eq_zero.mpr hz
        simp [twoCoreBlocks, List.count_replicate, show 0 ≠ a by omega, show 1 ≠ a by omega,
          show 2 ≠ a by omega, show 3 ≠ a by omega, hc]
    exact hp.eq_of_sortedLE hm.sortedLE_ofFn (twoCoreBlocks_sorted _ _ _ _)

#print axioms two_core_sorted_rows_covered
end Erdos151.Order67.MaximumCutTerra
