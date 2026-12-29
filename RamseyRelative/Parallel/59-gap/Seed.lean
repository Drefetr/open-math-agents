import Four

/-! The eight-cycle with its four antipodal chords. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Triple

/-- Edges c–d–w–z–c with both diagonals joining distinct vertices.
    Looplessness gives the remaining four inequalities. -/
def Square {α : Type} (Q : α → α → Prop) : Prop :=
  ∃ c d z w, Q c d ∧ Q c z ∧ Q d w ∧ Q z w ∧ c ≠ w ∧ d ≠ z

private def octagon : Enumeration (Fin 8) :=
  ⟨[0,1,2,3,4,5,6,7], by decide, by decide⟩

private abbrev adj (x y : Fin 8) : Prop :=
  x + 1 = y ∨ y + 1 = x ∨ x + 4 = y

private theorem octagon_host : Host adj :=
  ⟨by decide, by decide⟩

private theorem octagon_tf : TriangleFreeOn adj allV := by
  unfold TriangleFreeOn allV
  decide

open Classical in
private noncomputable def mark (S : Fin 8 → Prop) (x : Fin 8) : Nat :=
  if S x then 1 else 0

private theorem octagon_cap : Capped adj octagon.card 3 allV := by
  intro S _ h
  have edge (x y : Fin 8) (e : adj x y) : mark S x + mark S y ≤ 1 := by
    by_cases hx : S x
    · simp [mark, hx, (show ¬ S y from fun hy => h x y hx hy e)]
    · by_cases hy : S y <;> simp [mark, hx, hy]
  have size : octagon.card S = mark S 0 + (mark S 1 + (mark S 2 + (mark S 3 +
      (mark S 4 + (mark S 5 + (mark S 6 + (mark S 7 + 0))))))) := rfl
  -- Four choices on the cycle would force alternating vertices,
  -- but neither the even nor the odd alternation misses every chord.
  have e01 := edge 0 1 (by decide)
  have e12 := edge 1 2 (by decide)
  have e23 := edge 2 3 (by decide)
  have e34 := edge 3 4 (by decide)
  have e45 := edge 4 5 (by decide)
  have e56 := edge 5 6 (by decide)
  have e67 := edge 6 7 (by decide)
  have e70 := edge 7 0 (by decide)
  have e04 := edge 0 4 (by decide)
  have e15 := edge 1 5 (by decide)
  omega

theorem seed : ∃ (α : Type) (d : Enumeration α) (Q : α → α → Prop),
    Good d 3 Q ∧ d.card allV = 8 ∧ Square Q := by
  refine ⟨Fin 8, octagon, adj, ⟨octagon_host, octagon_tf, octagon_cap⟩,
    ?_, 0, 1, 4, 5, ?_⟩
  · simp [octagon, Enumeration.card, allV]
  · decide

end Erdos151.RamseyRelative.Gap
