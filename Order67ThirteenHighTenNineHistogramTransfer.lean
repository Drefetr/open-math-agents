import Mathlib

/-! Exact four-bin histogram identities for a nine-vertex neighbourhood. -/
namespace Erdos151.Order67.RankTenJoint

open Finset
open scoped BigOperators

def nineHistogramCell (P : Finset (Fin 67)) (a : Fin 67 → Nat) (i : Nat) : Nat :=
  (P.filter fun y => a y = i).card

private theorem sum_if_const_eq_cell (P : Finset (Fin 67)) (a : Fin 67 → Nat)
    (i c : Nat) :
    (∑ y ∈ P, if a y = i then c else 0) = nineHistogramCell P a i * c := by
  rw [← sum_filter]
  simp [nineHistogramCell]

private theorem sum_histogram_function (P : Finset (Fin 67)) (a : Fin 67 → Nat)
    (hA : ∀ y ∈ P, 1 ≤ a y ∧ a y ≤ 4) (s : Nat → Nat) :
    (∑ y ∈ P, s (a y)) =
      nineHistogramCell P a 1 * s 1 + nineHistogramCell P a 2 * s 2 +
        nineHistogramCell P a 3 * s 3 + nineHistogramCell P a 4 * s 4 := by
  have hPoint (y : Fin 67) (hy : y ∈ P) :
      s (a y) = (if a y = 1 then s 1 else 0) + (if a y = 2 then s 2 else 0) +
        (if a y = 3 then s 3 else 0) + (if a y = 4 then s 4 else 0) := by
    have ⟨hlo,hhi⟩ := hA y hy
    by_cases h1 : a y = 1
    · simp [h1]
    by_cases h2 : a y = 2
    · simp [h1,h2]
    by_cases h3 : a y = 3
    · simp [h1,h2,h3]
    have h4 : a y = 4 := by omega
    simp [h1,h2,h3,h4]
  calc
    _ = ∑ y ∈ P, ((if a y = 1 then s 1 else 0) + (if a y = 2 then s 2 else 0) +
        (if a y = 3 then s 3 else 0) + (if a y = 4 then s 4 else 0)) := by
      exact sum_congr rfl hPoint
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
      rw [sum_if_const_eq_cell P a 1 (s 1),sum_if_const_eq_cell P a 2 (s 2),
        sum_if_const_eq_cell P a 3 (s 3),sum_if_const_eq_cell P a 4 (s 4)]

theorem nine_histogram_transfer {P : Finset (Fin 67)} (hP : P.card = 9)
    (a : Fin 67 → Nat) (hA : ∀ y ∈ P, 1 ≤ a y ∧ a y ≤ 4) :
    let n1 := nineHistogramCell P a 1
    let n2 := nineHistogramCell P a 2
    let n3 := nineHistogramCell P a 3
    let n4 := nineHistogramCell P a 4
    n1 + n2 + n3 + n4 = 9 ∧
      (∑ y ∈ P, a y) = n1 + 2*n2 + 3*n3 + 4*n4 ∧
      (∑ y ∈ P, (a y - 2)) = n3 + 2*n4 ∧
      (P.filter fun y => 3 ≤ a y).card = n3+n4 ∧
      (∀ s : Nat → Nat, (∑ y ∈ P, s (a y)) = n1*s 1+n2*s 2+n3*s 3+n4*s 4) := by
  classical
  intro n1 n2 n3 n4
  have hPoint (y : Fin 67) (hy : y ∈ P) :
      (if a y = 1 then 1 else 0) + (if a y = 2 then 1 else 0) +
        (if a y = 3 then 1 else 0) + (if a y = 4 then 1 else 0) = 1 := by
    have ⟨hlo,hhi⟩ := hA y hy
    by_cases h1 : a y = 1
    · simp [h1]
    by_cases h2 : a y = 2
    · simp [h1,h2]
    by_cases h3 : a y = 3
    · simp [h1,h2,h3]
    have h4 : a y = 4 := by omega
    simp [h1,h2,h3,h4]
  have hCardSum : n1+n2+n3+n4 = 9 := by
    have hsum := sum_congr rfl hPoint
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at hsum
    rw [sum_if_const_eq_cell P a 1 1,sum_if_const_eq_cell P a 2 1,
      sum_if_const_eq_cell P a 3 1,sum_if_const_eq_cell P a 4 1] at hsum
    have hOnes : (∑ _y ∈ P, (1 : Nat)) = 9 := by simp [hP]
    omega
  have hSumA : (∑ y ∈ P, a y) = n1+2*n2+3*n3+4*n4 := by
    have hh := sum_histogram_function P a hA (fun x => x)
    omega
  have hSumSub : (∑ y ∈ P, (a y-2)) = n3+2*n4 := by
    have hh := sum_histogram_function P a hA (fun x => x-2)
    norm_num at hh ⊢
    omega
  have hCount : (P.filter fun y => 3 ≤ a y).card = n3+n4 := by
    have hPointCount (y : Fin 67) (hy : y ∈ P) :
        (if 3 ≤ a y then 1 else 0) = (if a y = 3 then 1 else 0) +
          (if a y = 4 then 1 else 0) := by
      have ⟨hlo,hhi⟩ := hA y hy
      by_cases h3 : a y = 3
      · simp [h3]
      by_cases h4 : a y = 4
      · simp [h4]
      · have h12 : a y = 1 ∨ a y = 2 := by omega
        rcases h12 with h1 | h2
        · simp [h1]
        · simp [h2]
    have hsum := sum_congr rfl hPointCount
    rw [sum_add_distrib,sum_if_const_eq_cell P a 3 1,sum_if_const_eq_cell P a 4 1] at hsum
    have hleft : (∑ y ∈ P, if 3 ≤ a y then 1 else 0) = (P.filter fun y => 3 ≤ a y).card := by
      rw [← sum_filter]
      simp
    rw [hleft] at hsum
    simpa [n3,n4] using hsum
  refine ⟨hCardSum,hSumA,hSumSub,hCount,?_⟩
  intro s
  have hh := sum_histogram_function P a hA s
  simpa [n1,n2,n3,n4] using hh

#print axioms nine_histogram_transfer
end Erdos151.Order67.RankTenJoint
