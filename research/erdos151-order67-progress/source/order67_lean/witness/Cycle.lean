import order67_lean.witness.Basic
import order67_lean.reduction.Degrees

/-! The hub of a five-cycle wheel needs exactly one internal link edge. -/

namespace Erdos151.Order67.WitnessCore.Tests

open Erdos151.Order67.Reduction

private def edge (u v : Fin 6) : Bool :=
  u != v && (u == 0 || v == 0 || u.val + 1 == v.val || v.val + 1 == u.val ||
    (u == 1 && v == 5) || (u == 5 && v == 1))

def wheel : Graph (Fin 6) where
  adj u v := edge u v = true
  symm := by decide
  loopless := by decide

def alternate (u : Fin 6) : Bool := u.val % 2 == 1

theorem wheel_free : K4Free wheel := by
  simp only [K4Free, Tri, wheel]
  decide

theorem hub_degree : degree wheel 0 = 5 := by
  have upper := count_disjoint_le (S := wheel.adj 0) (T := fun i => i = 0)
    (U := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun i h e => wheel.loopless 0 (e ▸ h))
  have lower := count_cover_le (S := wheel.adj 0) (T := fun i => i = 0)
    (U := fun _ => True) (by change ∀ i, True → edge 0 i ∨ i = 0; decide)
  rw [count_all, count_singleton] at upper lower
  unfold degree
  omega

theorem cycle_split : OneInside wheel (wheel.adj 0) alternate ∧
    wheel.adj 1 5 ∧ alternate 1 = alternate 5 := by
  have inside : ∀ x y, edge 0 x → edge 0 y → edge x y → alternate x = alternate y →
      (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) := by decide
  refine ⟨?_, rfl, rfl⟩
  intro x y z w hx hy xy bxy hz hw zw bzw
  rcases inside x y hx hy xy bxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases inside z w hz hw zw bzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem cycle_requires_exception (b : Fin 6 → Bool) :
    ∃ x y, wheel.adj 0 x ∧ wheel.adj 0 y ∧ wheel.adj x y ∧ b x = b y := by
  have odd : ∀ a b c d e : Bool, a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = a := by decide
  rcases odd (b 1) (b 2) (b 3) (b 4) (b 5) with h | h | h | h | h
  · exact ⟨1, 2, rfl, rfl, rfl, h⟩
  · exact ⟨2, 3, rfl, rfl, rfl, h⟩
  · exact ⟨3, 4, rfl, rfl, rfl, h⟩
  · exact ⟨4, 5, rfl, rfl, rfl, h⟩
  · exact ⟨5, 1, rfl, rfl, rfl, h⟩

theorem constant_fails : ¬ OneInside wheel (wheel.adj 0) (fun _ => false) := by
  intro h
  have bad := h (x := 1) (y := 2) (z := 3) (w := 4) rfl rfl rfl rfl rfl rfl rfl rfl
  revert bad
  decide

end Erdos151.Order67.WitnessCore.Tests
