import Order67Generalisation12GlobalArithmetic

/-! The final arithmetic assembly of the G12 `C`/`D` bounds.

The contact double count gives, for the clipped contact sum `Λ`,

`Λ ≤ F + M − P + 2 P₂`,

where `F` is the forbidden-contact total, `M` the marked-contact total, `P` the
`W` correction and `P₂` the number of affected ordered high pairs (at most
`H(H−1)`).  Since the per-root lower bound `L` satisfies `L ≤ Λ`, each score

`C = F + M − L − P`,   `D` the same shape

is at least `−2 P₂ ≥ −2H(H−1)`.

This module isolates that arithmetic so that the remaining graph content is
exactly the contact double count. -/

namespace Erdos151.Order67.G12
open Finset

/-- One G12 score inequality from the contact bound. -/
theorem g12_score_lower_of_contact_bound {C L Λ F M P P₂ : Int} {H : ℕ}
    (hC : C = F + M - L - P)
    (hL : L ≤ Λ)
    (hΛ : Λ ≤ F + M - P + 2 * P₂)
    (hP₂ : P₂ ≤ (H : Int) * ((H : Int) - 1)) :
    -2 * (H : Int) * ((H : Int) - 1) ≤ C := by
  nlinarith

/-- The summed form used for `∑ C` and `∑ D`. -/
theorem g12_sum_score_lower_of_contact_bound {n : ℕ}
    (C L Λ F M P : Fin n → Int) (P₂ : Int) (H : ℕ)
    (hC : ∀ v, C v = F v + M v - L v - P v)
    (hL : (∑ v, L v) ≤ ∑ v, Λ v)
    (hΛ : (∑ v, Λ v) ≤
      (∑ v, F v) + (∑ v, M v) - (∑ v, P v) + 2 * P₂)
    (hP₂ : P₂ ≤ (H : Int) * ((H : Int) - 1)) :
    -2 * (H : Int) * ((H : Int) - 1) ≤ ∑ v, C v := by
  have hsum : (∑ v, C v) =
      (∑ v, F v) + (∑ v, M v) - (∑ v, L v) - ∑ v, P v := by
    rw [show (∑ v, C v) = ∑ v, (F v + M v - L v - P v) from
      Finset.sum_congr rfl (fun v _ => hC v)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  nlinarith

#print axioms g12_score_lower_of_contact_bound
#print axioms g12_sum_score_lower_of_contact_bound
end Erdos151.Order67.G12
