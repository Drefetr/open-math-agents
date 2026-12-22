import Order67WeightedRetainedLowBudget

/-! Weighted retained rows for eleven grade-nine seven-spoke highs and two other highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem retained_rows_transpose
    {V : Type*} [DecidableEq V] {A L : Finset V} (R : V → Finset V)
    (hR : ∀ a ∈ A, R a ⊆ L) (f : V → ℕ) :
    (∑ a ∈ A, ∑ l ∈ R a, f l) = ∑ l ∈ L, (A.filter fun a => l ∈ R a).card * f l := by
  calc
    _ = ∑ a ∈ A, ∑ l ∈ L, (if l ∈ R a then f l else 0) := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter]
      have he : L.filter (fun l => l ∈ R a) = R a := by
        ext l
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hR a ha h, h⟩⟩
      rw [he]
    _ = ∑ l ∈ L, ∑ a ∈ A, (if l ∈ R a then f l else 0) := sum_comm
    _ = _ := sum_congr rfl fun _ _ => by rw [← sum_filter, sum_const, smul_eq_mul]

theorem adjacent_two_exterior_retained_row_weight
    {d r t : ℕ} (hd : d ≤ 5) (hrt : r + t ≤ d) (ht : t ≤ 1) :
    d + 7 * r + 3 * t ≤ 8 + 4 * (r * (d - 1)) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with h | h | h | h | h | h <;>
    subst d <;> simp_all <;> omega

theorem retained_row_weight
    {d r : ℕ} (hd : d ≤ 5) (hr : r ≤ d) :
    2 * d + 8 * r ≤ 10 + 5 * (r * (d - 1)) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with h | h | h | h | h | h <;>
    subst d <;> simp_all <;> omega

theorem retained_row_with_exterior_at_small_slack
    {d r t : ℕ} (hd : d ≤ 5) (hrt : r + t ≤ d) (ht : 0 < t)
    (hSlack : 10 + 5 * (r * (d - 1)) ≤ 2 * d + 8 * r + 2) : 4 ≤ d ∧ r = 0 := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with h | h | h | h | h | h <;>
    subst d <;> simp_all <;> omega

theorem retained_row_distinct_weight
    {d r : ℕ} (hd : d ≤ 5) (hr : r ≤ d) :
    2 * r ≤ 2 * (if 0 < r then 1 else 0) + r * (d - 1) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with h | h | h | h | h | h <;>
    subst d <;> by_cases h : 0 < r <;> simp_all <;> omega

open Classical in
theorem eleven_a_weighted_low_pool
    {G : SimpleGraph (Fin 67)} {H A D L : Finset (Fin 67)} (R : Fin 67 → Finset (Fin 67))
    (hA : A ⊆ H) (hD : D ⊆ H) (hAD : Disjoint A D)
    (hL : L.card = 54) (hLow : ∀ l ∈ L, bareContacts G H l ≤ 5)
    (hR : ∀ a ∈ A, R a ⊆ L.filter (Bare G a))
    (hInc : ∑ l ∈ L, bareContacts G H l = 89) (hDInc : ∑ l ∈ L, bareContacts G D l = 12)
    (hRet : ∑ a ∈ A, (R a).card = 55) :
    ((∀ l ∈ L, bareContacts G D l ≤ 1) →
      (∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1)) ≤ 18 → False) ∧
    ((∑ a ∈ A, ∑ l ∈ R a, (bareContacts G H l - 1)) ≤ 16 →
      ((L.filter (fun l => 0 < bareContacts G D l)).card ≤ 7 ∧
        ∀ l ∈ L, 0 < bareContacts G D l → 4 ≤ bareContacts G H l)) := by
  let d := bareContacts G H
  let t := bareContacts G D
  let r := fun l => (A.filter fun a => l ∈ R a).card
  let c := fun l => r l * (d l - 1)
  have hRT (l : Fin 67) : r l + t l ≤ d l := by
    let X := A.filter (fun a => l ∈ R a)
    let Y := D.filter (Bare G l)
    have hDXY : Disjoint X Y := hAD.mono (filter_subset _ _) (filter_subset _ _)
    have hx : X ⊆ H.filter (Bare G l) := by
      intro a ha
      obtain ⟨haA, hl⟩ := mem_filter.mp ha
      have h := (mem_filter.mp (hR a haA hl)).2
      exact mem_filter.mpr ⟨hA haA, ⟨h.1.symm, fun ⟨x, hxl, hxa⟩ => h.2 ⟨x, hxa, hxl⟩⟩⟩
    have hy := filter_subset_filter (Bare G l) hD
    have hc := card_le_card (union_subset hx hy)
    rw [card_union_of_disjoint hDXY] at hc
    exact hc
  have hRS (a : Fin 67) (ha : a ∈ A) : R a ⊆ L := (hR a ha).trans (filter_subset _ _)
  have hSumR := retained_rows_transpose R hRS (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at hSumR
  change (∑ a ∈ A, (R a).card) = ∑ l ∈ L, r l at hSumR
  have hSR : ∑ l ∈ L, r l = 55 := hSumR.symm.trans hRet
  have hSumC := retained_rows_transpose R hRS (fun l => d l - 1)
  change (∑ a ∈ A, ∑ l ∈ R a, (d l - 1)) = ∑ l ∈ L, c l at hSumC
  change (∑ l ∈ L, d l) = 89 at hInc
  change (∑ l ∈ L, t l) = 12 at hDInc
  constructor
  · intro ht hc
    rw [hSumC] at hc
    have h := sum_le_sum (s := L) (f := fun l => d l + 7 * r l + 3 * t l)
      (g := fun l => 8 + 4 * c l) (fun l hl => adjacent_two_exterior_retained_row_weight (hLow l hl) (hRT l) (ht l hl))
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hL, hInc, hDInc, hSR] at h
    omega
  · intro hc
    rw [hSumC] at hc
    let Dst := L.filter (fun l => 0 < r l)
    let E := fun l => 10 + 5 * c l - (2 * d l + 8 * r l)
    have hW (l : Fin 67) (hl : l ∈ L) : 2 * d l + 8 * r l ≤ 10 + 5 * c l :=
      retained_row_weight (hLow l hl) (by have h := hRT l; omega)
    have hBalance (l : Fin 67) (hl : l ∈ L) : E l + (2 * d l + 8 * r l) = 10 + 5 * c l := by
      have h := hW l hl
      change 10 + 5 * c l - (2 * d l + 8 * r l) + (2 * d l + 8 * r l) = _
      omega
    have hEq := sum_congr rfl hBalance
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hL, hInc, hSR] at hEq
    have hE : ∑ l ∈ L, E l ≤ 2 := by omega
    have hIf : (∑ l ∈ L, if 0 < r l then (1 : ℕ) else 0) = Dst.card := by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have hDistinct := sum_le_sum (s := L) (f := fun l => 2 * r l)
      (g := fun l => 2 * (if 0 < r l then 1 else 0) + c l) (fun l hl =>
        retained_row_distinct_weight (hLow l hl) (by have h := hRT l; omega))
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hSR, hIf] at hDistinct
    have h47 : 47 ≤ Dst.card := by omega
    have hLocal (l : Fin 67) (hl : l ∈ L) (htl : 0 < t l) : 4 ≤ d l ∧ r l = 0 := by
      have he := (single_le_sum (s := L) (f := E) (fun _ _ => Nat.zero_le _) hl).trans hE
      have hb := hBalance l hl
      have hSlack : 10 + 5 * c l ≤ 2 * d l + 8 * r l + 2 := by omega
      exact retained_row_with_exterior_at_small_slack (hLow l hl) (hRT l) htl hSlack
    have hLSub : L.filter (fun l => 0 < t l) ⊆ L \ Dst := by
      intro l hl
      obtain ⟨hlL, htl⟩ := mem_filter.mp hl
      refine mem_sdiff.mpr ⟨hlL, fun hh => ?_⟩
      have hz := (hLocal l hlL htl).2
      have hp := (mem_filter.mp hh).2
      omega
    have hSize := card_le_card hLSub
    rw [card_sdiff_of_subset (filter_subset _ _), hL] at hSize
    change (L.filter (fun l => 0 < t l)).card ≤ 54 - Dst.card at hSize
    exact ⟨by change (L.filter (fun l => 0 < t l)).card ≤ 7; omega, fun l hl h => (hLocal l hl h).1⟩

#print axioms eleven_a_weighted_low_pool
end Erdos151.Order67
