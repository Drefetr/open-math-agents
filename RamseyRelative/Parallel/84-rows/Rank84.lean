import Std

/-!
Integer part of the rank-eleven proof. A row records a vertex of the support of
the witness. The two counts for full and nonfull degree are hypotheses here.
All sums, including the exchange of the neighbour term, are over the support.
-/

namespace Erdos151.Rank84

structure Row where
  h : Int      -- witness degree
  d : Int      -- domain degree
  b : Int      -- ambient bare degree inside the domain
  m : Int      -- witness edges on the witness neighbourhood
  beta : Int   -- sum of d + b - 11 over witness neighbours
  ell : Int    -- extensions of the witness neighbourhood, excluding its centre

def K (s : Int) : Int := if s = 1 then 3 else if s = 2 then 8 else 17

def credit (v : Row) : Int := v.h * (v.d + v.b - 11)

structure Bounds (n : Int) (v : Row) : Prop where
  lo : 8 ≤ v.h
  bare : 0 ≤ v.b
  marked : v.h + v.b ≤ v.d
  hi : v.d ≤ 11
  extensions : v.d < 11 →
    v.ell ≤ v.b + v.b * (11 - v.h) + K (11 - v.h - v.b)
  ordinary : v.d < 11 → 2 * (n - 1 - v.h - v.ell) ≤ 10 * v.h + v.beta - 2 * v.m
  full : v.d = 11 →
    4 * (n - 12) - 22 ≤ 10 * v.h + v.beta - 2 * v.m + 20 * (11 - v.h)

theorem local_bound {n : Int} (hn : 52 ≤ n) (v : Row) (hv : Bounds n v) :
    9 * (v.h - 8) + 2 * (n - 52) ≤
      2 + (v.beta - credit v) + (3 * v.h - 2 * v.m) := by
  rcases v with ⟨h, d, b, m, beta, ell⟩
  rcases hv with ⟨lo, bare, marked, hi, ext, ordinary, full⟩
  simp only [credit] at *
  by_cases hd : d = 11
  · specialize full hd
    have : h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · have lt : d < 11 := by omega
    specialize ext lt
    specialize ordinary lt
    have : (h = 8 ∧ b = 0) ∨ (h = 8 ∧ b = 1) ∨ (h = 8 ∧ b = 2) ∨
        (h = 9 ∧ b = 0) ∨ (h = 9 ∧ b = 1) ∨ (h = 10 ∧ b = 0) := by omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [K] at ext <;> omega

def total (xs : List Row) (f : Row → Int) : Int := (xs.map f).sum

theorem aggregate {n : Int} (hn : 52 ≤ n) (xs : List Row)
    (hv : ∀ v ∈ xs, Bounds n v) :
    9 * (total xs Row.h - 8 * xs.length) +
        (if xs = [] then 0 else 2 * (n - 52)) ≤
      2 * (xs.length : Int) + (total xs Row.beta - total xs credit) +
        (3 * total xs Row.h - 2 * total xs Row.m) := by
  induction xs with
  | nil => simp [total]
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    have h := local_bound hn v hv.1
    specialize ih hv.2
    simp [total] at ih ⊢
    split at ih <;> omega

/-- No unsupported order comparison is used. The last three assumptions are
the neighbour sum identity, the triangle count and the excess floor. -/
theorem rank11_order (n : Int) (xs : List Row) (hsize : (xs.length : Int) ≤ n)
    (hv : ∀ v ∈ xs, Bounds n v)
    (exchange : total xs Row.beta = total xs credit)
    (triangles : 3 * total xs Row.h ≤ 2 * total xs Row.m)
    (excess : 16 ≤ total xs Row.h - 8 * xs.length) : n ≤ 51 := by
  by_cases h : n ≤ 51
  · exact h
  have hsum := aggregate (by omega : 52 ≤ n) xs hv
  split at hsum
  · rename_i he
    subst xs
    simp [total] at excess
  · omega

end Erdos151.Rank84

#print axioms Erdos151.Rank84.rank11_order
