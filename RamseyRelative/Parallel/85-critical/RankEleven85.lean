import Std

/-!
Arithmetic of the rank-eleven argument. RankEleven.md proves the graph
inputs, including the incidence sign, the individual inequalities and
the count of bare paths. The degree cases are summed with different
coefficients on the order N.
-/
namespace Erdos151.RamseyRelative.Eleven85

/-- At a slot of a ten-set without extensions the bare candidates are
isolated. Two bare candidates leave no other candidate. One leaves a
clique of size at most two. The general size bound is five. -/
theorem near_charge {bare marked : Nat}
    (cap : bare + marked ≤ 5) (alone : bare ≤ 2)
    (one : bare = 1 → marked ≤ 2) (two : bare = 2 → marked = 0) :
    2*bare + marked ≤ 5 := by omega

theorem top_charge {bare marked : Nat}
    (cap : bare + marked ≤ 2) (isolated : 0 < bare → bare + marked ≤ 1) :
    2*bare + marked ≤ 2 := by omega

structure Row where
  h : Int       -- Q degree
  d : Int       -- host degree
  b : Int       -- bare degree
  link : Int    -- Q link edges
  around : Int  -- sum of beta over Q neighbors
  y : Int       -- neighbors of bare degree eleven
  ext : Int     -- single extensions off the Q link

def Row.beta (v : Row) := v.b + v.d - 11

def Local (N : Int) (v : Row) : Prop :=
  8 ≤ v.h ∧ v.h ≤ v.d ∧ v.d ≤ 11 ∧ 0 ≤ v.b ∧ v.h + v.b ≤ v.d ∧ 0 ≤ v.y ∧
  (v.d = 11 → 4*N + 10*v.h + 2*v.link + 2*(11-v.h-v.y) ≤ 290 + v.around) ∧
  (v.d = 10 → 4*N + 10*v.h + 2*v.link ≤ 294 + v.around) ∧
  (v.d ≤ 9 → 2*N + 2*v.link ≤ 2 + 12*v.h + 2*v.ext + v.around) ∧
  (v.d ≤ 9 → v.ext ≤ 17) ∧ (v.d ≤ 9 → v.h = 9 → v.ext ≤ 8)

def total (f : Row → Int) (L : List Row) := (L.map f).sum
def excess := total fun v => v.h - 8

/-- Each row has its own Q-link term and its own neighbor sum. -/
theorem row_bound {N : Int} (hn : 50 ≤ N) (v : Row) (hv : Local N v) :
    2*(N-50) + 19*(v.h-8) + 2*(11-v.h-v.y) +
    (2*v.link-3*v.h) + v.h*v.beta - v.around ≤ 10 := by
  rcases hv with ⟨a,b,c,d,e,f,g,i,j,k,l⟩
  have cases : v.h = 8 ∨ v.h = 9 ∨ v.h = 10 ∨ v.h = 11 := by omega
  unfold Row.beta
  rcases cases with h|h|h|h <;> rw [h] <;> omega

/-- Keep the incidence correction and the two sums separate until all
vertices have been counted. -/
theorem rows_bound {N : Int} (hn : 50 ≤ N) (L : List Row)
    (ok : ∀ v ∈ L, Local N v) :
    2*(N-50)*(L.length : Int) + 19*excess L +
      2*(3*(L.length : Int) - excess L - total Row.y L) +
      total (fun v => 2*v.link-3*v.h) L +
      total (fun v => v.h*v.beta) L - total Row.around L ≤ 10*(L.length : Int) := by
  induction L with
  | nil => simp [total, excess]
  | cons v L ih =>
    have head := row_bound hn v (ok v (by simp))
    have tail := ih (fun w hw => ok w (by simp [hw]))
    simp only [excess, total, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one] at tail ⊢
    omega

/-- Degree bound from a top which is the independent neighborhood of
a vertex of bare degree eleven. -/
theorem outside_degree {N p : Int} (hn : 50 ≤ N)
    (hits : 2*(N-12)-11 ≤ 110-8*p) : p ≤ 5 := by omega

theorem path_term {p : Int} (h : 0 ≤ p) (hp : p ≤ 5) : p*(13-p) ≤ 40 := by
  have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases with e|e|e|e|e|e <;> simp [e]

theorem other_term {p : Int} (h : 0 ≤ p) (hp : p ≤ 10) : p*(10-p) ≤ 25 := by
  have cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
    p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e|e|e <;> simp [e]

/-- s counts Q vertices, H is their excess, m counts vertices of bare
degree eleven and A counts their contacts with Q. -/
theorem close {N s H m A : Int} (hn : 50 ≤ N) (hs : 0 < s)
    (he : 16 ≤ H) (hm : 0 ≤ m) (size : s+m ≤ N)
    (slots : A ≤ 3*s-H) (deg : A ≤ 5*m)
    (sum : 2*(N-50)*s + 19*H + 2*(3*s-H-A) ≤ 10*s)
    (paths : (2*s-11)*m ≤ 2*(3*s-H-A) + 40*m + 25*(N-s-m)) : False := by
  have g := Int.mul_nonneg (show 0 ≤ 2*(N-50) by omega) (show 0 ≤ s by omega)
  have ns : N ≤ 54 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show 10 ≤ 2*(N-50) by omega)
      (show 0 ≤ s by omega)
    omega
  have n : N = 50 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ 2*(N-50) by omega)
      (show 0 ≤ s by omega)
    omega
  by_cases h : s ≤ 32
  · have := Int.mul_le_mul_of_nonneg_right (show 51 ≤ 2*s-11 by omega) hm
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 55 ≤ 2*s-11 by omega) hm
    omega

theorem order_le_49 {N m : Int} (L : List Row)
    (nonempty : 0 < (L.length : Int))
    (ok : ∀ v ∈ L, Local N v)
    (he : 16 ≤ excess L)
    (inc : 0 ≤ total (fun v => 2*v.link-3*v.h) L)
    (symm : total (fun v => v.h*v.beta) L = total Row.around L)
    (hm : 0 ≤ m) (size : (L.length : Int)+m ≤ N)
    (slots : total Row.y L ≤ 3*(L.length : Int)-excess L)
    (deg : 50 ≤ N → total Row.y L ≤ 5*m)
    (paths : 50 ≤ N → (2*(L.length : Int)-11)*m ≤
       2*(3*(L.length : Int)-excess L-total Row.y L) + 40*m +
       25*(N-(L.length : Int)-m)) : N ≤ 49 := by
  apply Int.le_of_not_gt
  intro h
  have hn : 50 ≤ N := by omega
  have := rows_bound hn L ok
  exact close hn nonempty he hm size slots (deg hn) (by omega) (paths hn)

#print axioms near_charge
#print axioms top_charge
#print axioms row_bound
#print axioms rows_bound
#print axioms outside_degree
#print axioms path_term
#print axioms other_term
#print axioms close
#print axioms order_le_49
end Erdos151.RamseyRelative.Eleven85
