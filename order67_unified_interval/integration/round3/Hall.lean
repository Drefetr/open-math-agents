import Std

/-! Conditional arithmetic for Hall exchanges. In this file aa is the
    number of internal bare edges, e is the induced marked excess and
    u is the active degree slack. The graph argument supplies the
    assignments of exceptional vertices and the local price bounds. -/
namespace Erdos151.Order67.Integration.Hall

private theorem list_cap (V : Nat) (xs : List Nat)
    (bound : ∀ x ∈ xs, x ≤ V) : xs.sum ≤ V * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => bound y (by simp [hy]))
    have hx := bound x (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Assign each exceptional exterior vertex to one end of one blocking
    bare edge. Each end receives at most five charges of at most V. -/
theorem exception_budget (V : Nat) (edges : List (List Nat × List Nat))
    (capacity : ∀ p ∈ edges, p.1.length ≤ 5 ∧ p.2.length ≤ 5)
    (cost : ∀ p ∈ edges, ∀ x ∈ p.1 ++ p.2, x ≤ V) :
    (edges.map (fun p => (p.1 ++ p.2).sum)).sum ≤ 10 * V * edges.length := by
  induction edges with
  | nil => simp
  | cons p ps ih =>
    have rest := ih (fun q h => capacity q (by simp [h])) (fun q h => cost q (by simp [h]))
    obtain ⟨l, r⟩ := capacity p (by simp)
    have len : (p.1 ++ p.2).length ≤ 10 := by rw [List.length_append]; omega
    have charge := Nat.le_trans (list_cap V _ (cost p (by simp))) (Nat.mul_le_mul_left V len)
    rw [Nat.mul_comm V 10] at charge
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- The three lower bounds on repeat counts depend on the number of
    triple positions. Each blocked pair accounts for at least two
    shared positions, including all triple positions. -/
theorem overlap (ab ac bc triples η : Nat)
    (repeats : η = ab + ac + bc + 2 * triples) :
    let g := (if ab + triples ≥ 2 then 1 else 0) +
             (if ac + triples ≥ 2 then 1 else 0) +
             (if bc + triples ≥ 2 then 1 else 0)
    (triples = 0 → 2 * g ≤ η) ∧
    (triples = 1 → 2 + g ≤ η) ∧
    (2 ≤ triples → 4 ≤ η) := by
  dsimp only
  split <;> split <;> split <;> omega

/-- Add the inner and exterior inequalities after clearing denominators.
    The signed price sum cancels and the exchange payments are charged
    against the same sum of centre surpluses. -/
theorem aggregate (gross floors surplus loss prices paid exceptions : Int)
    (inside outside t s V e aa u : Int)
    (balance : gross = floors + surplus + loss)
    (inner : gross - prices + t * (e + 2 * aa) + s * u ≤ inside + floors)
    (exterior : prices ≤ outside + loss + paid + exceptions)
    (payments : paid ≤ surplus) (budget : exceptions ≤ 10 * V * aa) :
    t * e + (2 * t - 10 * V) * aa + s * u ≤ inside + outside := by
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm t 2] at inner
  rw [Int.sub_mul]
  omega

theorem cap25 (e aa u : Nat) (even : e % 2 = 0)
    (pair : 633 * e + 966 * aa + 435 * u ≤ 18903) :
    e ≤ 28 ∧ (e = 28 → aa ≤ 1 ∧ u ≤ 2 ∧ (aa = 1 → u = 0)) := by omega

theorem cap26 (e aa u : Nat) (even : e % 2 = 0)
    (pair : 645 * e + 990 * aa + 453 * u ≤ 22350)
    (triple : aa = 0 → 603 * e + 411 * u ≤ 20334) :
    e ≤ 32 := by omega

theorem cap27 (e aa u : Nat) (even : e % 2 = 0)
    (pair : 269 * e + 418 * aa + 185 * u ≤ 10623) :
    e ≤ 38 := by omega

theorem cap28 (e aa u : Nat) (even : e % 2 = 0)
    (pair : 4845 * e + 7290 * aa + 3309 * u ≤ 219390)
    (triple : aa = 0 → 429 * e + 285 * u ≤ 18678) :
    e ≤ 42 := by omega

theorem cap29 (e aa u : Nat) (even : e % 2 = 0)
    (pair : 213 * e + 306 * aa + 144 * u ≤ 10917)
    (triple : aa = 0 → 222 * e + 150 * u ≤ 10938) :
    e ≤ 48 := by omega

end Erdos151.Order67.Integration.Hall

#print axioms Erdos151.Order67.Integration.Hall.exception_budget
#print axioms Erdos151.Order67.Integration.Hall.overlap
#print axioms Erdos151.Order67.Integration.Hall.aggregate
#print axioms Erdos151.Order67.Integration.Hall.cap25
#print axioms Erdos151.Order67.Integration.Hall.cap26
#print axioms Erdos151.Order67.Integration.Hall.cap27
#print axioms Erdos151.Order67.Integration.Hall.cap28
#print axioms Erdos151.Order67.Integration.Hall.cap29

namespace Erdos151.Order67.Integration.Hall

/-- Endpoint consequences of verified crossing price lines. -/
theorem top25 (aa u c : Nat)
    (pair : 1248 * 28 + 2256 * aa + 852 * u + 93 * c ≤ 37068)
    (triple : aa = 0 → 1176 * 28 + 780 * u + 63 * c ≤ 34116) :
    aa = 0 ∧ u ≤ 1 ∧ c ≤ 18 ∧ (u = 1 → c ≤ 6) := by omega

theorem top27 (aa u c r H : Nat)
    (pair : 1162 * 38 + 2222 * aa + 814 * u + 132 * c ≤ 46230)
    (triple : aa = 0 → 4910 * 38 + 3254 * u + 295 * c ≤ 187050)
    (cut : c = 0 ∨ 5 ≤ c) (exterior : c = 0 → r = 0)
    (order : H + r + 27 = 67) :
    aa = 0 ∧ u = 0 ∧ c = 0 ∧ H = 40 := by omega

/-- For a fixed orientation, characterize exactly which original
    internal counts z can yield b with gain G and positive edits p,q. -/
theorem insertion (z b G p q : Nat) :
    (∃ i j : Nat, b = z + p + i ∧ G = 2 * (p + i) + q + j) ↔
      (z + p ≤ b ∧ 2 * b + q ≤ G + 2 * z) := by
  constructor
  · rintro ⟨i, j, h, g⟩
    omega
  · intro h
    exact ⟨b - (z + p), G - (2 * (b - z) + q), by omega, by omega⟩

end Erdos151.Order67.Integration.Hall

#print axioms Erdos151.Order67.Integration.Hall.top25
#print axioms Erdos151.Order67.Integration.Hall.top27
#print axioms Erdos151.Order67.Integration.Hall.insertion
