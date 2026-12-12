import Order67ThirteenHighTwelveCommonBarePairSum

/-! Three four-rows with at most one off-root incidence need eleven lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem three_four_bare_rows_low_incidence_card
    (R D : Finset (Fin 67)) (hR : R.card = 3)
    (hRow : ∀ x ∈ R, bareContacts G D x = 4)
    (hOff : ∀ x ∈ R, (∑ y ∈ R.erase x, bareContacts G (D.filter (Bare G x)) y) ≤ 1) :
    11 ≤ D.card := by
  let a (l : Fin 67) := bareContacts G R l
  have hTotal : (∑ l ∈ D, a l) = 12 := by
    dsimp [a]
    rw [sum_bareContacts_comm D R]
    calc
      _ = ∑ _x ∈ R, (4 : ℕ) := sum_congr rfl hRow
      _ = 12 := by simp [hR]
  have hEach (x : Fin 67) (hx : x ∈ R) :
      (∑ y ∈ R, bareContacts G (D.filter (Bare G x)) y) ≤ 5 := by
    have hSelf : bareContacts G (D.filter (Bare G x)) x = 4 := by
      change ((D.filter (Bare G x)).filter (Bare G x)).card = 4
      have hh : (D.filter (Bare G x)).filter (Bare G x) = D.filter (Bare G x) :=
        filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
      rw [hh]
      exact hRow x hx
    have hAdd := sum_erase_add R (fun y => bareContacts G (D.filter (Bare G x)) y) hx
    have hh := hOff x hx
    omega
  have hSquareUpper : (∑ l ∈ D, a l * a l) ≤ 15 := by
    have hh := sum_le_sum hEach
    have hConst : (∑ _x ∈ R, (5 : ℕ)) = 15 := by simp [hR]
    rw [hConst,bare_pairs_cross_sum_identity] at hh
    exact hh
  have hScalar (l : Fin 67) (_ : l ∈ D) : 2 * (a l - 1) + a l ≤ a l * a l := by
    have ha : a l ≤ 3 := by
      dsimp [a]
      exact (card_filter_le _ _).trans_eq hR
    interval_cases ha' : a l <;> simp [ha']
  have hSum := sum_le_sum hScalar
  have hBound : 2 * (∑ l ∈ D, (a l - 1)) + (∑ l ∈ D, a l) ≤
      ∑ l ∈ D, a l * a l := by
    simpa only [sum_add_distrib, ← mul_sum] using hSum
  let N := D.filter fun l => a l ≠ 0
  have hSplitEach (l : Fin 67) (_ : l ∈ D) :
      a l = (if a l ≠ 0 then 1 else 0) + (a l - 1) := by
    by_cases hl : a l = 0 <;> simp [hl] <;> omega
  have hSplit : (∑ l ∈ D, a l) = N.card + ∑ l ∈ D, (a l - 1) := by
    rw [sum_congr rfl hSplitEach,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hNsub : N ⊆ D := filter_subset _ _
  have hNle := card_le_card hNsub
  omega

#print axioms three_four_bare_rows_low_incidence_card
end Erdos151.Order67.AfterIsolation
