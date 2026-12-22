import order67_lean.witness.Core
import order67_lean.witness.Cycle

/-! Boundary checks on spanning restrictions and restoration. -/

namespace Erdos151.Order67.WitnessCore.Tests

open Erdos151.Order67.Reduction

theorem empty_restriction {n : Nat} (G : Graph (Fin n)) :
    Colourable (inherited G (fun _ => False)) ∧
    ∀ x, ¬ live G (fun _ => False) x := by
  have none : ∀ x, ¬ live G (fun _ => False) x := fun _ h => live_subset h
  exact ⟨colourable_iff_live_empty.mpr none,none⟩

def triangle : Graph (Fin 3) where
  adj i j := i ≠ j
  symm := fun h => Ne.symm h
  loopless := fun _ h => h rfl

def pair (i : Fin 3) : Prop := i ≠ 2

/-- The only completing neighbour is excluded. Inheritance retains the edge. -/
theorem outside_completion :
    (inherited triangle pair).adj 0 1 ∧ ¬ (marked (restrict triangle pair)).adj 0 1 := by
  refine ⟨?_,?_⟩
  · change ((0 : Fin 3) ≠ 1 ∧ (∃ i : Fin 3, i ≠ 0 ∧ i ≠ 1)) ∧
      (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2
    decide
  rintro ⟨_,k,h,g⟩
  have no : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → i ≠ 2 → False := by decide
  exact no k h.1 g.1 h.2.1

theorem isolate :
    ¬ support (inherited triangle pair) 2 ∧ order (inherited triangle pair) = 2 := by
  have iso : ¬ support (inherited triangle pair) 2 := fun ⟨_,e⟩ => e.2.1 rfl
  refine ⟨iso,?_⟩
  have edge := outside_completion.1
  apply count_eq_length (S := support (inherited triangle pair)) [0,1] (by decide)
  intro i
  have cases3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases cases3 i with rfl|rfl|rfl
  · exact iff_of_true (by decide) ⟨1,edge⟩
  · exact iff_of_true (by decide) ⟨0,(inherited triangle pair).symm edge⟩
  · exact iff_of_false (by decide) iso

/-- All rim edges are true. The internal rim edge 1–5 has two true
endpoints under alternate, so using the given orientation would fail. -/
theorem cycle_restore :
    ∃ f, Good wheel f ∧ ∀ i j, (withoutVertex wheel 0).adj i j → f i j = true := by
  have hc : Good (withoutVertex wheel 0) (fun _ _ => true) := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro i j k ij jk ki _
    have near : ∀ x, x ≠ 0 → wheel.adj 0 x := by
      simp only [wheel]
      decide
    exact wheel_free 0 i j k (near i ij.2.1) (near j jk.2.1) (near k ki.2.1)
      ⟨ij.1,jk.1,ki.1⟩
  exact restore_vertex hc ⟨alternate,cycle_split.1⟩

theorem wheel_not_minimal : ¬ Minimal wheel := by
  intro m
  have d := minimum_degree wheel_free m (v := 0) ⟨1,rfl⟩
  rw [hub_degree] at d
  omega

end Erdos151.Order67.WitnessCore.Tests
