import Transport

/-! Count disjoint unions and select an exact number of labels while keeping
a prescribed set. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

open Erdos151.RamseyRelative.Components (BothRows)

variable {α : Type} {d : Enumeration α} {A B : α → Prop} {m : Nat}

theorem card_empty (d : Enumeration α) : d.card (fun _ => False) = 0 := by
  unfold Enumeration.card
  induction d.labels with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem card_union (d : Enumeration α) (apart : Apart A B) :
    d.card (BothRows A B) = d.card A + d.card B := by
  unfold Enumeration.card
  induction d.labels with
  | nil => rfl
  | cons x xs ih =>
    simp only [weight_cons, ih]
    by_cases a : A x
    · simp [BothRows, a, (show ¬ B x from apart x a), Nat.add_assoc]
    · by_cases b : B x <;> simp [BothRows, a, b] <;> omega

/-- Subtract one copy of the common centre. -/
theorem overlap_card (d : Enumeration α) (A B : α → Prop) (v : α)
    (ha : A v) (hb : B v) : d.card (BothRows A B) + 1 ≤ d.card A + d.card B := by
  let T := fun z => B z ∧ z ≠ v
  have small := d.mono (DegreeThree.Insert v T) B (by
    rintro z (rfl|hz)
    · exact hb
    · exact hz.1)
  rw [d.counts v T (fun h => h.2 rfl)] at small
  have sub : Inside (BothRows A B) (BothRows A T) := by
    rintro z (hz|hz)
    · exact .inl hz
    · by_cases e : z = v
      · exact .inl (e.symm ▸ ha)
      · exact .inr ⟨hz, e⟩
  have bound := Nat.le_trans (d.mono _ _ sub) (d.union_le A T)
  omega

theorem card_comp (d : Enumeration α) (A : α → Prop) :
    d.card A + d.card (fun x => ¬ A x) = d.card allV := by
  rw [← card_union d (A := A) (B := fun x => ¬ A x) (fun _ a na => na a)]
  have e : BothRows A (fun x => ¬ A x) = allV :=
    funext fun x => propext (iff_of_true (Classical.em (A x)) trivial)
  rw [e]

theorem card_insert_le (d : Enumeration α) (x : α) (A : α → Prop) :
    d.card (DegreeThree.Insert x A) ≤ d.card A + 1 := by
  by_cases a : A x
  · have sub : Inside (DegreeThree.Insert x A) A := by
      rintro y (rfl|h)
      · exact a
      · exact h
    exact Nat.le_succ_of_le (d.mono _ _ sub)
  · exact Nat.le_of_eq (d.counts x A a)

/-- Include all prescribed labels, filling up from their complement. -/
theorem fill (small : d.card A ≤ m) (le : m ≤ d.card allV) :
    ∃ T, Inside A T ∧ d.card T = m := by
  have total := card_comp d A
  obtain ⟨B, sub, size⟩ := Repair.extract_rank (d := d) (k := m - d.card A)
    (fun x => ¬ A x) (by omega)
  have sep : Apart A B := fun x ax bx => sub x bx ax
  refine ⟨BothRows A B, fun _ h => .inl h, ?_⟩
  rw [card_union d sep, size]
  omega

end Erdos151.RamseyRelative.Gap
