import Order67G11LowerLinks

/-!
Integer bounds on the sum of marked complement degrees sent to high
neighbours. All subsets of recipients work with the same bound.
-/
namespace Erdos151.Order67.G11.LowerLinks
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

def tail (lo hi budget size t : ℕ) : ℕ :=
  if t ≤ lo then budget - size*t else if hi ≤ t then 0
  else ((budget-size*lo)*(hi-t))/(hi-lo)

private theorem upper_line {lo hi x t : ℕ} (l : lo ≤ t) (u : t ≤ hi) (b : x ≤ hi) :
    (x-t)*(hi-lo) ≤ (x-lo)*(hi-t) := by
  by_cases a : x ≤ t
  · simp [Nat.sub_eq_zero_of_le a]
  have h : (x-t)*(t-lo) ≤ (t-lo)*(hi-t) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  conv_lhs => rw [show hi-lo = (hi-t)+(t-lo) by omega, Nat.mul_add]
  conv_rhs => rw [show x-lo = (x-t)+(t-lo) by omega, Nat.add_mul]
  exact Nat.add_le_add_left h _

private theorem sum_mono (S : Finset (Fin n)) {a b : Fin n → ℕ}
    (h : ∀ i ∈ S, a i ≤ b i) : ∑ i ∈ S, a i ≤ ∑ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj))

private theorem sum_times (S : Finset (Fin n)) (a : Fin n → ℕ) (k : ℕ) :
    (∑ i ∈ S, a i) * k = ∑ i ∈ S, (a i * k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,Nat.add_mul,ih]

theorem tail_bound (S : Finset (Fin n)) (u : Fin n → ℕ) {lo hi budget : ℕ}
    (box : ∀ i ∈ S, lo ≤ u i ∧ u i ≤ hi)
    (total : (∑ i ∈ S, u i) ≤ budget) (t : ℕ) :
    (∑ i ∈ S, (u i - t)) ≤ tail lo hi budget S.card t := by
  have small (j) (le : j ≤ lo) :
      (∑ i ∈ S, (u i - j)) ≤ budget - S.card*j := by
    have h : (∑ i ∈ S, (u i - j)) + (∑ _i ∈ S, j) = ∑ i ∈ S, u i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i h => Nat.sub_add_cancel (le.trans (box i h).1)
    rw [sum_const,smul_eq_mul] at h
    omega
  unfold tail
  split
  · exact small _ (by omega)
  split
  · apply le_of_eq
    exact sum_eq_zero fun i h => Nat.sub_eq_zero_of_le ((box i h).2.trans (by omega))
  apply (Nat.le_div_iff_mul_le (by omega : 0 < hi-lo)).mpr
  refine le_trans ?_ (Nat.mul_le_mul_right _ (small lo le_rfl))
  rw [sum_times,sum_times]
  exact sum_mono S fun i h => upper_line (by omega) (by omega) (box i h).2

theorem marked_subset_bound (S A : Finset (Fin n)) (sub : A ⊆ S) (u : Fin n → ℕ)
    {lo hi budget : ℕ} (box : ∀ i ∈ S, lo ≤ u i ∧ u i ≤ hi)
    (total : (∑ i ∈ S, u i) ≤ budget) (t : ℕ) :
    (∑ i ∈ A, u i) ≤ A.card*t + tail lo hi budget S.card t := by
  let f (i) := u i - t
  have h₁ : (∑ i ∈ A, u i) ≤ (∑ _i ∈ A, t) + ∑ i ∈ A, f i := by
    rw [← sum_add_distrib]
    exact sum_mono A fun i _ => by unfold f; omega
  rw [sum_const,smul_eq_mul] at h₁
  have split := sum_sdiff (f := f) sub
  have h₂ : (∑ i ∈ S, f i) ≤ tail lo hi budget S.card t := tail_bound S u box total t
  omega

/-- In the LP application S is the marked link, g its degree function,
k an independence bound, delta a minimum degree bound, and m an edge
count lower bound. -/
theorem link_tail_bound (S A : Finset (Fin n)) (sub : A ⊆ S) (g : Fin n → ℕ)
    {k delta m : ℕ} (degree : ∀ i ∈ S, delta ≤ g i ∧ g i ≤ k ∧ g i < S.card)
    (count : 2*m ≤ ∑ i ∈ S, g i) (t : ℕ) :
    let h := S.card
    (∑ i ∈ A, (h-1-g i)) ≤ A.card*t +
      tail (h-1-k) (h-1-delta) (h*(h-1)-2*m) h t := by
  intro h
  let u (i) := h-1-g i
  have eq : (∑ i ∈ S, u i) + (∑ i ∈ S, g i) = ∑ _i ∈ S, (h-1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (by have := (degree i hi).2.2; unfold h; omega)
  rw [sum_const,smul_eq_mul] at eq
  apply marked_subset_bound S A sub u
  · intro i hi
    have := degree i hi
    unfold u
    omega
  · change _ = h*(h-1) at eq
    omega

#print axioms tail_bound
#print axioms marked_subset_bound
#print axioms link_tail_bound
end Erdos151.Order67.G11.LowerLinks
