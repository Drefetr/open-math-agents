import order67_lean.hall27.Choice
import order67_lean.hall27.GroupContacts
import order67_lean.hall27.Floors

/-! The same ambient choices simultaneously certify both estimates.
An anchor with five marked singles has no bare single. The empty-group
unit in the budget therefore absorbs its possible odd remainder. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

theorem gather {G : Host} {S A : Set67} (h : Local27 G S) (sub : ∀ x, A x → S x) :
    ∃ J : V → Set67, (∀ x, A x → ∀ y, J x y → singM G S A x y) ∧
      (∀ x, A x → Independent G (J x)) ∧
      2 * gSum A (singM G S A) ≤ 5 * gSum A J ∧
      gSum A (singM G S A) + gSum A (singB G S A) ≤ 2 * gSum A J + budget A (singB G S A) := by
  let M := singM G S A
  let B := singB G S A
  have pick (x : V) : ∃ U : Set67, A x →
      (∀ y, U y → M x y) ∧ Independent G U ∧
      2 * count (M x) ≤ 5 * count U ∧
      count (M x) ≤ 2 * count U + (if count (M x) = 5 then 1 else 0) := by
    by_cases ax : A x
    · have cap : count (M x) + count (B x) ≤ 5 := single_limit h sub ax
      obtain ⟨U,good⟩ := choose_singles (T := M x) (x := x) h.four
        (fun _ m => single_mark m) (by omega)
      exact ⟨U,fun _ => good⟩
    · exact ⟨fun _ => False,fun a => (ax a).elim⟩
  let J := fun x => Classical.choose (pick x)
  have info (x : V) (ax : A x) := Classical.choose_spec (pick x) ax
  refine ⟨J,fun x ax => (info x ax).1,fun x ax => (info x ax).2.1,?_,?_⟩
  · unfold gSum
    rw [← total_mul,← total_mul]
    apply total_le
    intro x
    by_cases ax : A x
    · have bound : 2 * count (M x) ≤ 5 * count (J x) := (info x ax).2.2.1
      simp only [keep,if_pos ax]
      change 2 * (count (M x) : Int) ≤ 5 * (count (J x) : Int)
      omega
    · simp [keep,ax]
  · unfold gSum budget
    rw [← total_mul,← total_add,← total_add]
    apply total_le
    intro x
    by_cases ax : A x
    · have bound : count (M x) ≤ 2 * count (J x) + (if count (M x) = 5 then 1 else 0) :=
        (info x ax).2.2.2
      have cap : count (M x) + count (B x) ≤ 5 := single_limit h sub ax
      simp only [keep,if_pos ax]
      change (count (M x) : Int) + count (B x) ≤ 2 * (count (J x) : Int) + max 1 (count (B x) : Int)
      split at bound <;> omega
    · simp [keep,ax]

end Erdos151.Order67.LocalHall
