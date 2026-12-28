import NestedCheck

namespace Erdos151.Cap21.Nested
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

def GoodLine (m : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)}, S.card = m →
  G.CliqueFree 3 → (∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) →
  (∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 21) →
  0 ≤ ∑ x ∈ S, f (graphDegree G x)

theorem of_cost {m : ℕ} {c : Data} {f : ℕ → ℤ} (v : Valid c m)
    (h : (List.range 22).all fun d => decide (0 ≤ 256*f d + cost c m d)) :
    GoodLine m f := by
  intro n S G size tf sup cap
  have le := comparison v size tf sup cap
  have pt (x) (hx : x ∈ S) : (0 : ℤ) ≤ 256*f (graphDegree G x) + cost c m (graphDegree G x) :=
    of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr
      (Nat.lt_succ_of_le (reduce size tf sup cap hx).1)))
  have t := Finset.sum_nonneg pt
  rw [sum_add_distrib,← mul_sum] at t
  omega

#print axioms of_cost
end
end Erdos151.Cap21.Nested
