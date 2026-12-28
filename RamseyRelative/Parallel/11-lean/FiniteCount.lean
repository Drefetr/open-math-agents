import Capacity

/-!
Finite predicate cardinality for the outside-support argument.
The two inequalities work even for lists with repetitions. For insertion
and the disjoint sum of vertex types we use complete, duplicate-free lists.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Classical

variable {α β : Type}

noncomputable def weight (S : α → Prop) (xs : List α) : Nat :=
  xs.foldr (fun a n => (if S a then 1 else 0) + n) 0

@[simp] theorem weight_nil (S : α → Prop) : weight S [] = 0 := rfl

@[simp] theorem weight_cons (S : α → Prop) (a : α) (xs : List α) :
    weight S (a :: xs) = (if S a then 1 else 0) + weight S xs := rfl

@[simp] theorem weight_append (S : α → Prop) (xs ys : List α) :
    weight S (xs ++ ys) = weight S xs + weight S ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

@[simp] theorem weight_map (S : β → Prop) (f : α → β) (xs : List α) :
    weight S (xs.map f) = weight (fun a => S (f a)) xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem weight_mono (xs : List α) (A B : α → Prop) (h : Inside A B) :
    weight A xs ≤ weight B xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [weight_cons, weight_cons]
    refine Nat.add_le_add ?_ ih
    by_cases ha : A a
    · simp [ha, h a ha]
    · simp [ha]

theorem weight_union_le (xs : List α) (A B : α → Prop) :
    weight (BothRows A B) xs ≤ weight A xs + weight B xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [weight_cons]
    rw [Nat.add_add_add_comm]
    refine Nat.add_le_add ?_ ih
    by_cases ha : A a <;> by_cases hb : B a <;> simp [BothRows, ha, hb]

theorem weight_insert (x : α) (S : α → Prop) (hx : ¬ S x)
    (xs : List α) (nd : xs.Nodup) :
    weight (DegreeThree.Insert x S) xs =
      weight S xs + (if x ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [weight_cons, weight_cons, ih tail]
    by_cases he : x = y
    · subst y
      simp [DegreeThree.Insert, hx, fresh, Nat.add_comm]
    · simp [DegreeThree.Insert, he, Ne.symm he, Nat.add_assoc]

structure Enumeration (α : Type) where
  labels : List α
  nodup : labels.Nodup
  covers : ∀ a, a ∈ labels

namespace Enumeration

noncomputable def card (d : Enumeration α) (S : α → Prop) : Nat :=
  weight S d.labels

theorem mono (d : Enumeration α) (A B : α → Prop) (h : Inside A B) :
    d.card A ≤ d.card B :=
  weight_mono d.labels A B h

theorem union_le (d : Enumeration α) (A B : α → Prop) :
    d.card (BothRows A B) ≤ d.card A + d.card B :=
  weight_union_le d.labels A B

theorem counts (d : Enumeration α) : Counts d.card := by
  intro x S hx
  unfold card
  rw [weight_insert x S hx d.labels d.nodup]
  simp [d.covers x]

def sum (d : Enumeration α) (e : Enumeration β) : Enumeration (Sum α β) where
  labels := d.labels.map Sum.inl ++ e.labels.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map Sum.inl (fun _ _ ne eq => ne (Sum.inl.inj eq)) d.nodup
    · exact List.Pairwise.map Sum.inr (fun _ _ ne eq => ne (Sum.inr.inj eq)) e.nodup
    · intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      intro eq
      cases eq
  covers := by
    intro a
    cases a with
    | inl x => exact List.mem_append.mpr (.inl (List.mem_map_of_mem (d.covers x)))
    | inr y => exact List.mem_append.mpr (.inr (List.mem_map_of_mem (e.covers y)))

theorem card_sum (d : Enumeration α) (e : Enumeration β) (S : Sum α β → Prop) :
    (d.sum e).card S = d.card (fun i => S (.inl i)) + e.card (fun i => S (.inr i)) := by
  simp only [card, sum, weight_append, weight_map]

end Enumeration
end Erdos151.RamseyRelative.Direct
