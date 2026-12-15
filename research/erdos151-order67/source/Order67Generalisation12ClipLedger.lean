import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! G12 contact clipping. All contact quantities here are doubled.
This module separates clipping and the signed score ledger from the incidence transports. -/

namespace Erdos151.Order67.G12
open Finset
open scoped BigOperators Classical

/-- A selected pair may regain four units after deducting its bare-path mass.
For any other pair there must be no deducted mass. -/
theorem clip_pair_two_units {charge raw q : ℕ} {affected : Prop}
    [Decidable affected]
    (hraw : charge ≤ raw) (hclip : charge ≤ 4)
    (hq : 2 * q ≤ raw) (hzero : ¬ affected → q = 0) :
    charge + 2 * q ≤ raw + (if affected then 4 else 0) := by
  by_cases hp : affected
  · simp only [if_pos hp]
    omega
  · simp only [if_neg hp]
    have hz := hzero hp
    omega

/-- The two counts differ only in their raw budget. The loss from clipping is shared. -/
theorem clip_sum_two_units {α : Type*} [DecidableEq α]
    (S P : Finset α) (charge raw q : α → ℕ)
    (hPS : P ⊆ S)
    (hraw : ∀ x ∈ S, charge x ≤ raw x)
    (hclip : ∀ x ∈ S, charge x ≤ 4)
    (hq : ∀ x ∈ S, 2 * q x ≤ raw x)
    (hzero : ∀ x ∈ S, x ∉ P → q x = 0) :
    (∑ x ∈ S, charge x) + 2 * (∑ x ∈ S, q x) ≤
      (∑ x ∈ S, raw x) + 4 * P.card := by
  classical
  have hs := Finset.sum_le_sum (s := S)
    (f := fun x => charge x + 2 * q x)
    (g := fun x => raw x + if x ∈ P then 4 else 0)
    (fun x hx => clip_pair_two_units (hraw x hx) (hclip x hx)
      (hq x hx) (hzero x hx))
  have hp : S.filter (fun x => x ∈ P) = P := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hPS h, h⟩⟩
  have hcard : (∑ x ∈ S, if x ∈ P then (4 : ℕ) else 0) = 4 * P.card := by
    rw [← Finset.sum_filter, hp]
    simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hcard] using hs

/-- Signed ledger: no natural subtraction and no division by two. Here H2 is
H*(H-1) in signed units, T is the path mass, and A the bare-adjacent ordered pairs.
The result is the bound consumed by the doubled C/D terms of scaledScore. -/
theorem doubled_score_of_clip_ledger
    {score L clipped raw rawBudget T P A H2 : ℤ}
    (hL : L ≤ clipped)
    (hClip : clipped + 2 * T ≤ raw + 4 * P)
    (hRaw : raw ≤ rawBudget)
    (hPairs : P + A ≤ H2)
    (hScore : score = rawBudget - L - 2 * (T + 2 * A)) :
    -4 * H2 ≤ score := by omega

/-- Keep the factors from the compact scan; do not pass C2,D2 into an
undoubled interface. Coefficients a,c,g,ell can be specialised to either stage. -/
theorem doubled_population_arithmetic
    {r C2 D2 E score a c g ell H2 : ℤ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hr : 0 ≤ r) (hC : -4 * H2 ≤ C2) (hD : -4 * H2 ≤ D2)
    (hE : E = 0) (hScore : score = a * r + 100 * (c * C2 + g * D2 + 2 * ell * E)) :
    0 ≤ score + 400 * (c + g) * H2 := by
  have hcr := mul_le_mul_of_nonneg_left hC hc
  have hdr := mul_le_mul_of_nonneg_left hD hg
  have har := mul_nonneg ha hr
  rw [hScore, hE]
  nlinarith

#print axioms clip_pair_two_units
#print axioms clip_sum_two_units
#print axioms doubled_score_of_clip_ledger
#print axioms doubled_population_arithmetic
end Erdos151.Order67.G12
