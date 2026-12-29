import Rank

/-! Exhaustive Boolean tables for the finite predicate model. -/

namespace Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct

variable {α β : Type}

theorem labels_all (d : Enumeration α) (p : α → Bool) :
    d.labels.all p = true ↔ ∀ x, p x = true := by
  simp [List.all_eq_true, d.covers]

theorem labels_any (d : Enumeration α) (p : α → Bool) :
    d.labels.any p = true ↔ ∃ x, p x = true := by
  simp [List.any_eq_true, d.covers]

theorem filter_card (d : Enumeration α) (p : α → Bool) :
    (d.labels.filter p).length = d.card (fun x => p x = true) := by
  unfold Enumeration.card
  induction d.labels with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

variable [DecidableEq α] [DecidableEq β]

private def tables : List α → List (α → Bool)
  | [] => [fun _ => false]
  | x :: xs => (tables xs).flatMap fun f =>
      [false, true].map fun b y => if y = x then b else f y

private theorem tables_complete (xs : List α) (S : α → Prop) :
    ∃ f ∈ tables xs, ∀ y ∈ xs, f y = true ↔ S y := by
  classical
  induction xs with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons x xs ih =>
    obtain ⟨f, mem, ok⟩ := ih
    let b := decide (S x)
    have bit : b ∈ [false, true] := by cases b <;> simp
    refine ⟨_, List.mem_flatMap.mpr ⟨f, mem, List.mem_map_of_mem bit⟩, ?_⟩
    intro y hy
    by_cases eq : y = x
    · simp [eq, b]
    · simp [eq, ok y ((List.mem_cons.mp hy).resolve_left eq)]

def predicates (d : Enumeration α) : List (α → Bool) :=
  tables d.labels

theorem predicates_complete (d : Enumeration α) (S : α → Prop) :
    ∃ p ∈ predicates d, (fun x => p x = true) = S := by
  obtain ⟨p, mem, ok⟩ := tables_complete d.labels S
  exact ⟨p, mem, funext fun x => propext (ok x (d.covers x))⟩

def relations (d : Enumeration α) (e : Enumeration β) : List (α → β → Bool) :=
  (tables (d.labels.flatMap fun x => e.labels.map (Prod.mk x))).map fun f x y => f (x, y)

theorem relations_complete (d : Enumeration α) (e : Enumeration β) (R : α → β → Prop) :
    ∃ r ∈ relations d e, (fun x y => r x y = true) = R := by
  obtain ⟨f, mem, ok⟩ := tables_complete
    (d.labels.flatMap fun x => e.labels.map (Prod.mk x)) (fun z => R z.1 z.2)
  refine ⟨_, List.mem_map_of_mem mem, ?_⟩
  exact funext fun x => funext fun y => propext (ok (x, y)
    (List.mem_flatMap.mpr ⟨x, d.covers x, List.mem_map_of_mem (e.covers y)⟩))

end Erdos151.RamseyRelative.Triple
