import Order67ThirteenHighTwelveCommonBarePairSum
import Mathlib.Tactic.IntervalCases

/-! Five repeated marked incidences force two marks to share two lows. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem three_mark_repeats_two_common (M L : Finset (Fin 67)) (hM : M.card = 3)
    (hRow : ∀ x ∈ M, (L.filter (Bare G x)).card = 8)
    (hRepeat : 5 ≤ ∑ l ∈ L, (bareContacts G M l - 1)) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧
      2 ≤ bareContacts G (L.filter (Bare G x)) y := by
  by_contra hNo
  have hPair (x : Fin 67) (hx : x ∈ M) (y : Fin 67) (hy : y ∈ M) (hxy : x ≠ y) :
      bareContacts G (L.filter (Bare G x)) y ≤ 1 := by
    by_contra hn
    exact hNo ⟨x,hx,y,hy,hxy,by omega⟩
  have hEach (x : Fin 67) (hx : x ∈ M) :
      (∑ y ∈ M, bareContacts G (L.filter (Bare G x)) y) ≤ 10 := by
    have hErase : (M.erase x).card = 2 := by rw [card_erase_of_mem hx,hM]
    have hOne (y : Fin 67) (hy : y ∈ M.erase x) :
        bareContacts G (L.filter (Bare G x)) y ≤ 1 :=
      hPair x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    have hRest := sum_le_sum hOne
    have hConst : (∑ _y ∈ M.erase x, (1 : Nat)) = 2 := by simp [hErase]
    rw [hConst] at hRest
    have hSelf : bareContacts G (L.filter (Bare G x)) x = 8 := by
      change ((L.filter (Bare G x)).filter (Bare G x)).card = 8
      have hh : (L.filter (Bare G x)).filter (Bare G x) = L.filter (Bare G x) :=
        filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
      rw [hh]
      exact hRow x hx
    have hAdd := sum_erase_add M (fun y => bareContacts G (L.filter (Bare G x)) y) hx
    omega
  have hUpper := sum_le_sum hEach
  have hConst : (∑ _x ∈ M, (10 : Nat)) = 30 := by simp [hM]
  rw [hConst,bare_pairs_cross_sum_identity] at hUpper
  have hTotal : (∑ l ∈ L, bareContacts G M l) = 24 := by
    rw [sum_bareContacts_comm L M]
    calc
      _ = ∑ _x ∈ M, (8 : Nat) := sum_congr rfl hRow
      _ = 24 := by simp [hM]
  have hPoint (l : Fin 67) (_ : l ∈ L) :
      2 * (bareContacts G M l - 1) + bareContacts G M l ≤
        bareContacts G M l * bareContacts G M l := by
    have ha : bareContacts G M l ≤ 3 := (card_filter_le _ _).trans_eq hM
    interval_cases hh : bareContacts G M l <;> simp [hh]
  have hSum := sum_le_sum hPoint
  have hLower : 2 * (∑ l ∈ L, (bareContacts G M l - 1)) +
      (∑ l ∈ L, bareContacts G M l) ≤
      ∑ l ∈ L, bareContacts G M l * bareContacts G M l := by
    simpa only [sum_add_distrib, ← mul_sum] using hSum
  omega

#print axioms three_mark_repeats_two_common
end Erdos151.Order67.AfterIsolation
