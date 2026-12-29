import Std

/-!
Scalar part of the forced-four argument at rank eleven.
The graph-to-count deductions are in README.md. All sums and scores use integers.
-/

namespace Trace88

structure Row where
  h : Int  -- degree in the critical subgraph
  d : Int  -- degree in the chosen restriction
  b : Int  -- ambient bare degree there
  l : Int  -- extensions
  r : Int  -- all four in the critical neighbourhood
  t : Int  -- three in it and the fourth a bare contact
  e : Int  -- degree eleven

def score (v : Row) : Int := 2 + (v.d - 2 + v.b) * v.h + 2 * v.l

def ordinary (h b l : Int) : Prop :=
  (h = 8 ∧ b ≤ 2 ∧ l ≤ 9 - 2*b) ∨
  (h = 9 ∧ b ≤ 1 ∧ l ≤ 4 - b) ∨
  (h = 10 ∧ b = 0 ∧ l ≤ 1)

def full (h b l : Int) : Prop :=
  (h = 8 ∧ ((b = 0 ∧ l ≤ 19) ∨ (b = 1 ∧ l ≤ 12) ∨
    (b = 2 ∧ l ≤ 11) ∨ (b = 3 ∧ l ≤ 12))) ∨
  (h = 9 ∧ ((b = 0 ∧ l ≤ 8) ∨ (b ≥ 1 ∧ l ≤ 6))) ∨
  (h = 10 ∧ l ≤ 3) ∨ (h = 11 ∧ l = 0)

def admissible (v : Row) : Prop :=
  0 ≤ v.b ∧ v.h + v.b ≤ v.d ∧ 0 ≤ v.e ∧ v.e ≤ 1 ∧ v.d ≤ 10 + v.e ∧
  ((v.r = 0 ∧ v.t = 0 ∧ ordinary v.h v.b v.l) ∨
   (v.r = 0 ∧ v.t = 1 ∧ 1 ≤ v.b ∧ ordinary v.h (v.b - 1) v.l) ∨
   (v.r = 1 ∧ v.t = 0 ∧ full v.h v.b v.l))

theorem local_bound (v : Row) (hv : admissible v) :
    score v + 3 * (v.h - 8) ≤ 92 + 12*v.r + 4*v.t + 18*v.e := by
  unfold score
  unfold admissible ordinary full at hv
  have hh : v.h = 8 ∨ v.h = 9 ∨ v.h = 10 ∨ v.h = 11 := by omega
  rcases hh with h | h | h | h <;> rw [h] <;> omega

theorem overlap_bound (r t : Int) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    12*r + 4*t ≤ (2*r + t)*(r+t-1) + 24 := by
  by_cases h : r+t ≤ 9
  · have h₁ := Int.mul_nonneg ht (show 0 ≤ 9-(r+t) by omega)
    have h₂ : 0 ≤ (r+t-3)*(r+t-4) := by
      by_cases k : r+t ≤ 3
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact Int.mul_nonneg (by omega) (by omega)
    grind
  · have h₁ := Int.mul_nonneg hr (show 0 ≤ r+t-9 by omega)
    have h₂ := Int.mul_nonneg (show 0 ≤ r+t by omega) (show 0 ≤ r+t-5 by omega)
    grind


def excess (v : Row) := v.h - 8
def total (f : Row → Int) (vs : List Row) := (vs.map f).sum

theorem sum_bound (vs : List Row) (h : ∀ v ∈ vs, admissible v) :
    total score vs + 3 * total excess vs ≤ 92 * (vs.length : Int) +
      12 * total Row.r vs + 4 * total Row.t vs + 18 * total Row.e vs ∧
    0 ≤ total Row.r vs ∧ 0 ≤ total Row.t vs := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have a := h v (by simp)
    have u := local_bound v a
    have k := ih (fun w hw => h w (by simp [hw]))
    have n : 0 ≤ v.r ∧ 0 ≤ v.t := by unfold admissible at a; omega
    simp only [total, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, excess] at k ⊢
    omega

/-- Order bound under the critical witness, trace and contact counts. -/
theorem forced_four (vs : List Row) (N : Int)
    (rows : ∀ v ∈ vs, admissible v)
    (high : total Row.e vs ≤ 1)
    (witness : 16 ≤ total excess vs)
    (count : 2 * N * (vs.length : Int) +
      (2 * total Row.r vs + total Row.t vs) * (total Row.r vs + total Row.t vs - 1)
        ≤ total score vs) : N ≤ 45 := by
  obtain ⟨a, b, c⟩ := sum_bound vs rows
  have h := overlap_bound _ _ b c
  by_cases hN : N ≤ 45
  · exact hN
  have k := Int.mul_le_mul_of_nonneg_right (show 92 ≤ 2 * N by omega)
    (show 0 ≤ (vs.length : Int) by omega)
  omega

#print axioms local_bound
#print axioms overlap_bound
#print axioms sum_bound
#print axioms forced_four
end Trace88
