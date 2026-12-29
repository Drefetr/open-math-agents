import Expose
import Low

/-! The unconditional four-point comparison, including the exact output
order, a square for the next step and an actual extremal function. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop} {q n m : Nat}

theorem forget_square (h : WithSquare q n) : Realized q n := by
  obtain ⟨β, t, K, g, eq, _⟩ := h
  exact ⟨β, t, K, g, eq⟩

/-- Keep the four witnesses of a square while cutting down the order. -/
theorem trim_square (h : WithSquare q n) (four : 4 ≤ m) (le : m ≤ n) :
    WithSquare q m := by
  obtain ⟨α, d, Q, g, rfl, a, b, z, w, ab, az, bw, zw, aw, bz⟩ := h
  let S := DegreeThree.Insert a (DegreeThree.Insert b
    (DegreeThree.Insert z (DegreeThree.Insert w (fun _ => False))))
  have small : d.card S ≤ 4 := by
    have step (x : α) (P : α → Prop) {k : Nat} (ub : d.card P ≤ k) :
        d.card (DegreeThree.Insert x P) ≤ k + 1 :=
      Nat.le_trans (card_insert_le d x P) (Nat.succ_le_succ ub)
    exact step _ _ (step _ _ (step _ _ (step _ _ (Nat.le_of_eq (card_empty d)))))
  obtain ⟨T, sub, size⟩ := fill (Nat.le_trans small four) le
  let K (x y : Subtype T) := Q x.val y.val
  have good : Good (select d T) q K :=
    induced_good g.1 g.2.1 g.2.2 _ (f := @Subtype.val α T) (fun _ _ => Subtype.ext)
      (fun _ => trivial) (fun _ _ => Iff.rfl)
  exact ⟨Subtype T, select d T, K, good, (select_card d T).trans size,
    ⟨a, sub a (.inl rfl)⟩, ⟨b, sub b (.inr (.inl rfl))⟩,
    ⟨z, sub z (.inr (.inr (.inl rfl)))⟩, ⟨w, sub w (.inr (.inr (.inr (.inl rfl))))⟩,
    ab, az, bw, zw, (fun e => aw (congrArg Subtype.val e)),
    (fun e => bz (congrArg Subtype.val e))⟩

theorem iterate_square (h : WithSquare q n) (j : Nat) :
    WithSquare (q+j) (n+4*j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨β, t, K, good, eq, sq⟩ := ih
    have next := square_step good sq
    rw [eq] at next
    simpa only [Nat.mul_succ, Nat.add_assoc] using next

theorem linear_family (hq : 3 ≤ q) : WithSquare q (4*q-4) := by
  have h := iterate_square (show WithSquare 3 8 from seed) (q-3)
  rwa [show 3 + (q-3) = q by omega, show 8 + 4*(q-3) = 4*q-4 by omega] at h

/-- No graph, degree or edge condition besides the input Good. The output
has exactly four additional vertices and has a reusable four-cycle. -/
theorem four_point (h : Good d q Q) (hq : 3 ≤ q) :
    WithSquare (q+1) (d.card allV + 4) := by
  by_cases high : ∃ x, 3 ≤ d.card (Q x)
  · obtain ⟨x, hx⟩ := high
    exact high_step h x hx
  · have low : ∀ x, d.card (Q x) ≤ 2 := by
      intro x
      exact Nat.le_of_not_gt (fun big => high ⟨x, big⟩)
    have bound := low_bound h low
    exact trim_square (linear_family (q := q+1) (by omega)) (by omega) (by omega)

theorem realized_step (h : Realized q n) (hq : 3 ≤ q) :
    Realized (q+1) (n+4) := by
  obtain ⟨α, d, Q, g, rfl⟩ := h
  exact forget_square (four_point g hq)

theorem realized_iterate (h : Realized q n) (hq : 3 ≤ q) (j : Nat) :
    Realized (q+j) (n+4*j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have next := realized_step ih (by omega)
    simpa only [Nat.mul_succ, Nat.add_assoc] using next

theorem maximum_step (a : Maximum q n) (b : Maximum (q+1) m) (hq : 3 ≤ q) :
    n+4 ≤ m :=
  b.2 _ (realized_step a.1 hq)

theorem ramsey_gap (hq : 3 ≤ q) : M q + 4 ≤ M (q+1) :=
  maximum_step (maximum q) (maximum (q+1)) hq

theorem iterated_gap (hq : 3 ≤ q) (j : Nat) : M q + 4*j ≤ M (q+j) :=
  (maximum (q+j)).2 _ (realized_iterate (maximum q).1 hq j)

theorem linear_lower (hq : 3 ≤ q) : 4*q-4 ≤ M q :=
  (maximum q).2 _ (forget_square (linear_family hq))

end Erdos151.RamseyRelative.Gap
